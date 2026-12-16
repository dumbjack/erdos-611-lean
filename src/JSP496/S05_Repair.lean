module

public import JSP496.S02_Hall
public import JSP496.S03_OldForest
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max

@[expose] public section

/- S05: Deterministic repair lemma on the unlifted forest graph `F₀` from `PHASE-SEED.md`.
   Given a damaged vertex set `D`, if every root is available and every non-root level `j`
   has at most `cap (j + 1)` unavailable nodes, then (under `RobustHall` on `L`) there
   exists a maximal independent set `S` of `oldGraph F L` completely disjoint from `D`. -/

namespace JSP496

open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-- Surviving slots of internal node `(j, x)`: listed slots with at least one
    undamaged guard copy outside `D`. -/
noncomputable def survivingSlots (F : ForestSpec) (L : SlotLists F)
    (D : Finset (OldVert F L)) (j : Fin F.h) (x : Fin (F.r (j.val + 1))) :
    Finset (Fin (F.K (j.val + 1))) :=
  (L j x).filter fun s =>
    ∃ (hs : s ∈ L j x) (c : Fin (F.w (j.val + 1))), Sum.inr ⟨j, x, s, hs, c⟩ ∉ D

/-- A tree node is available relative to `D` if:
    - at level `0` (leaf): the leaf is not in `D`;
    - at level `j + 1` (internal): at least `8` slots in `L j x` survive. -/
def nodeAvail (F : ForestSpec) (L : SlotLists F)
    (D : Finset (OldVert F L)) (u : TreeNode F) : Prop :=
  if h0 : u.1.val = 0 then
    Sum.inl ⟨u.2.val, by simpa [h0, ForestSpec.r_zero] using u.2.isLt⟩ ∉ D
  else
    8 ≤ (survivingSlots F L D
      ⟨u.1.val - 1, by have := u.1.isLt; omega⟩
      ⟨u.2.val, by rw [Nat.sub_add_cancel (by omega)]; exact u.2.isLt⟩).card

theorem nodeAvail_leaf (F : ForestSpec) (L : SlotLists F)
    (D : Finset (OldVert F L)) (ℓ : Fin F.m) :
    nodeAvail F L D (leafNode F ℓ) ↔ Sum.inl ℓ ∉ D := by
  simp [nodeAvail, leafNode]

theorem nodeAvail_internal (F : ForestSpec) (L : SlotLists F)
    (D : Finset (OldVert F L)) (j : Fin F.h) (x : Fin (F.r (j.val + 1))) :
    nodeAvail F L D (internalNode F j x) ↔ 8 ≤ (survivingSlots F L D j x).card := by
  simp [nodeAvail, internalNode]

/-- Deterministic repairability condition on a damaged vertex set `D ⊆ OldVert F L`. -/
def Repairable (F : ForestSpec) (L : SlotLists F) (cap : ℕ → ℕ)
    (D : Finset (OldVert F L)) : Prop :=
  (∀ u : TreeNode F, u.1.val = F.h → nodeAvail F L D u) ∧
  ∀ j : Fin F.h,
    (Finset.univ.filter fun x : Fin (F.r j.val) =>
      ¬ nodeAvail F L D ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, x⟩).card ≤ cap (j.val + 1)

/-- If `D` is `Repairable` and `L` satisfies `RobustHall` at every internal level,
    then `oldGraph F L` has a maximal independent set disjoint from `D`. -/
theorem S05_repair_mis (F : ForestSpec) (L : SlotLists F) (cap : ℕ → ℕ)
    (D : Finset (OldVert F L))
    (hhall : ∀ j : Fin F.h, RobustHall (F.r (j.val + 1)) (F.K (j.val + 1)) (cap (j.val + 1)) (L j))
    (hrep : Repairable F L cap D) :
    ∃ S : Finset (OldVert F L), MIS (oldGraph F L) S ∧ ∀ v ∈ S, v ∉ D := by
  rcases hrep with ⟨hroots, hunavail⟩
  -- Candidate nodes: available internal nodes with at least one unavailable child.
  let cand : Finset (TreeNode F) := Finset.univ.filter fun u =>
    nodeAvail F L D u ∧ 0 < u.1.val ∧
      ∃ v : TreeNode F, v.1.val + 1 = u.1.val ∧ IsAnc F u v ∧ ¬ nodeAvail F L D v
  -- Keep ancestry-maximal elements of `cand`.
  let M : Finset (TreeNode F) := cand.filter fun u => ∀ w ∈ cand, IsAnc F w u → w = u
  have hM_sub : M ⊆ cand := Finset.filter_subset _ _
  -- Step 1: Every damaged leaf lies below some node in `M`.
  have hcov_dmg : ∀ ℓ : Fin F.m, Sum.inl ℓ ∈ D → ∃ u ∈ M, IsAnc F u (leafNode F ℓ) := by
    intro ℓ hℓD
    let kSet : Finset ℕ := (Finset.range (F.h + 1)).filter fun k =>
      ∃ hk : k ≤ F.h, nodeAvail F L D (anc F (leafNode F ℓ) k (Nat.zero_le _) hk)
    have hkne : kSet.Nonempty := ⟨F.h, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), le_rfl, hroots _ rfl⟩⟩
    let k0 := kSet.min' hkne
    have hk0_mem : k0 ∈ kSet := Finset.min'_mem kSet hkne
    obtain ⟨_, hk0h, hk0_avail⟩ := Finset.mem_filter.mp hk0_mem
    have hk0_pos : 0 < k0 := by
      by_contra h0
      have hk0z : k0 = 0 := by omega
      have ha0 : nodeAvail F L D (anc F (leafNode F ℓ) 0 (Nat.zero_le _) (Nat.zero_le _)) := by
        simpa [hk0z] using hk0_avail
      have heq : anc F (leafNode F ℓ) 0 (Nat.zero_le _) (Nat.zero_le _) = leafNode F ℓ :=
        Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.div_one _)))
      rw [heq, nodeAvail_leaf] at ha0
      exact ha0 hℓD
    let u0 := anc F (leafNode F ℓ) k0 (Nat.zero_le _) hk0h
    let v0 := anc F (leafNode F ℓ) (k0 - 1) (Nat.zero_le _) (by omega)
    have hv0_na : ¬ nodeAvail F L D v0 := by
      intro hv0a
      have hm : k0 - 1 ∈ kSet := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by omega, hv0a⟩
      have hle := Finset.min'_le kSet (k0 - 1) hm
      omega
    have hu0_cand : u0 ∈ cand := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk0_avail, hk0_pos, v0, ?_, ?_, hv0_na⟩
      · change k0 - 1 + 1 = k0; omega
      · exact isAnc_of_common_desc F (isAnc_anc F _ _ _ _) (isAnc_anc F _ _ _ _)
          (show k0 - 1 ≤ k0 by omega)
    let above : Finset (TreeNode F) := cand.filter fun w => IsAnc F w u0
    have habove_ne : above.Nonempty := ⟨u0, Finset.mem_filter.mpr ⟨hu0_cand, isAnc_refl F u0⟩⟩
    obtain ⟨w, hw_mem, hw_max⟩ := Finset.exists_max_image above (fun w => w.1.val) habove_ne
    obtain ⟨hw_cand, hwu0⟩ := Finset.mem_filter.mp hw_mem
    refine ⟨w, Finset.mem_filter.mpr ⟨hw_cand, ?_⟩, isAnc_trans F hwu0 (isAnc_anc F _ _ _ _)⟩
    intro w' hw'_cand hw'w
    have hw'_ab : w' ∈ above := Finset.mem_filter.mpr ⟨hw'_cand, isAnc_trans F hw'w hwu0⟩
    have hle := hw_max w' hw'_ab
    have hge := hw'w.1
    exact isAnc_eq_of_eq_lvl F hw'w (isAnc_refl F w) (Fin.ext (by omega))
  -- Step 2: Nodes in `M` are pairwise incomparable.
  have hM_incomp : ∀ u1 ∈ M, ∀ u2 ∈ M, u1 ≠ u2 → ¬ Comparable F u1 u2 := by
    intro u1 h1 u2 h2 hne hcomp
    rcases hcomp with h12 | h21
    · exact hne ((Finset.mem_filter.mp h2).2 u1 (hM_sub h1) h12)
    · exact hne ((Finset.mem_filter.mp h1).2 u2 (hM_sub h2) h21).symm
  -- Step 3: Per-level slice of `M` has size at most `cap (j + 1)`, and each has ≥ 8 surviving slots.
  let slice : (j : Fin F.h) → Finset (Fin (F.r (j.val + 1))) :=
    fun j => Finset.univ.filter fun x => internalNode F j x ∈ M
  have hslice_avail : ∀ (j : Fin F.h) (x : Fin (F.r (j.val + 1))), x ∈ slice j →
      survivingSlots F L D j x ⊆ L j x ∧ 8 ≤ (survivingSlots F L D j x).card := by
    intro j x hx
    have hxm : internalNode F j x ∈ cand := hM_sub (Finset.mem_filter.mp hx).2
    exact ⟨Finset.filter_subset _ _,
      (nodeAvail_internal F L D j x).mp (Finset.mem_filter.mp hxm).2.1⟩
  have hslice_card : ∀ j : Fin F.h, (slice j).card ≤ cap (j.val + 1) := by
    intro j
    have hch : ∀ x : Fin (F.r (j.val + 1)), x ∈ slice j →
        ∃ y : Fin (F.r j.val),
          IsAnc F (internalNode F j x) ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, y⟩ ∧
          ¬ nodeAvail F L D ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, y⟩ := by
      intro x hx
      obtain ⟨v, hvlvl, hanc, hvna⟩ := (Finset.mem_filter.mp (hM_sub (Finset.mem_filter.mp hx).2)).2.2.2
      rcases v with ⟨⟨vl, hvl⟩, vy⟩
      dsimp [internalNode] at hvlvl
      have : vl = j.val := by omega
      subst this
      exact ⟨vy, hanc, hvna⟩
    refine le_trans ?_ (hunavail j)
    refine Finset.card_le_card_of_injOn
      (fun x => if hx : x ∈ slice j then (hch x hx).choose else ⟨0, F.r_pos j.val⟩) ?_ ?_
    · intro x hx
      have hx' : x ∈ slice j := hx
      simp only [hx', dite_true]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hch x hx').choose_spec.2⟩
    · intro x1 hx1 x2 hx2 heq
      have h1 : x1 ∈ slice j := hx1
      have h2 : x2 ∈ slice j := hx2
      simp only [h1, h2, dite_true] at heq
      have ha1 := (hch x1 h1).choose_spec.1
      have ha2 := (hch x2 h2).choose_spec.1
      rw [← heq] at ha2
      have hnode := isAnc_eq_of_eq_lvl F ha1 ha2 rfl
      exact eq_of_heq (Sigma.ext_iff.mp hnode).2
  -- Step 4: Apply `RobustHall` per level to pick distinct surviving slots and undamaged guards.
  have hslot_ex : ∀ j : Fin F.h, ∃ f : Fin (F.r (j.val + 1)) → Fin (F.K (j.val + 1)),
      (∀ x ∈ slice j, f x ∈ survivingSlots F L D j x) ∧
      (∀ x1 ∈ slice j, ∀ x2 ∈ slice j, f x1 = f x2 → x1 = x2) := fun j =>
    (hhall j).2 (slice j) (hslice_card j) (survivingSlots F L D j) (hslice_avail j)
  let slotOf : (j : Fin F.h) → Fin (F.r (j.val + 1)) → Fin (F.K (j.val + 1)) :=
    fun j => (hslot_ex j).choose
  have hguard_ex : ∀ (u : TreeNode F), u ∈ M →
      ∃ q : Guard F L, q.treeNode = u ∧ q.slot = slotOf q.lvl q.node ∧ Sum.inr q ∉ D := by
    intro u hu
    rcases u with ⟨⟨k, hk⟩, y⟩
    have hpos : 0 < k := (Finset.mem_filter.mp (hM_sub hu)).2.2.1
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    let j : Fin F.h := ⟨k', by omega⟩
    let x : Fin (F.r (j.val + 1)) := y
    have hxs : x ∈ slice j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
    have hsurv : slotOf j x ∈ survivingSlots F L D j x := (hslot_ex j).choose_spec.1 x hxs
    obtain ⟨hs, c, hnotD⟩ := (Finset.mem_filter.mp hsurv).2
    exact ⟨⟨j, x, slotOf j x, hs, c⟩, rfl, rfl, hnotD⟩
  let pickGuard : {u : TreeNode F // u ∈ M} → Guard F L :=
    fun u => (hguard_ex u.1 u.2).choose
  let Sguards : Finset (Guard F L) := M.attach.image pickGuard
  let Sleaves : Finset (Fin F.m) := Finset.univ.filter fun ℓ =>
    ∀ u ∈ M, ¬ IsAnc F u (leafNode F ℓ)
  let S : Finset (OldVert F L) :=
    Sleaves.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ Sguards.map ⟨Sum.inr, Sum.inr_injective⟩
  have hmem_S_inl : ∀ ℓ, Sum.inl ℓ ∈ S ↔ ℓ ∈ Sleaves := by intro ℓ; simp [S]
  have hmem_S_inr : ∀ q, Sum.inr q ∈ S ↔ q ∈ Sguards := by intro q; simp [S]
  refine ⟨S, ⟨?_, ?_⟩, ?_⟩
  -- Independence
  · intro a ha b hb hadj
    cases a with
    | inl ℓ1 =>
      cases b with
      | inl _ => exact hadj
      | inr q =>
        have hℓ := (hmem_S_inl ℓ1).mp ha
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ((hmem_S_inr q).mp hb)
        have htn := (hguard_ex u.1 u.2).choose_spec.1
        have hcov : IsAnc F u.1 (leafNode F ℓ1) := htn ▸ hadj
        exact (Finset.mem_filter.mp hℓ).2 u.1 u.2 hcov
    | inr q1 =>
      cases b with
      | inl ℓ2 =>
        have hℓ := (hmem_S_inl ℓ2).mp hb
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ((hmem_S_inr q1).mp ha)
        have htn := (hguard_ex u.1 u.2).choose_spec.1
        have hcov : IsAnc F u.1 (leafNode F ℓ2) := htn ▸ hadj
        exact (Finset.mem_filter.mp hℓ).2 u.1 u.2 hcov
      | inr q2 =>
        obtain ⟨u1, _, rfl⟩ := Finset.mem_image.mp ((hmem_S_inr q1).mp ha)
        obtain ⟨u2, _, rfl⟩ := Finset.mem_image.mp ((hmem_S_inr q2).mp hb)
        rcases hadj with ⟨hqne, hcomp | ⟨hlvl, hslot⟩⟩
        · have hune : u1.1 ≠ u2.1 := fun h => hqne (by
            have : u1 = u2 := Subtype.ext h; rw [this])
          have ht1 := (hguard_ex u1.1 u1.2).choose_spec.1
          have ht2 := (hguard_ex u2.1 u2.2).choose_spec.1
          rw [ht1, ht2] at hcomp
          exact hM_incomp u1.1 u1.2 u2.1 u2.2 hune hcomp
        · set g1 := pickGuard u1
          set g2 := pickGuard u2
          have ht1 : g1.treeNode = u1.1 := (hguard_ex u1.1 u1.2).choose_spec.1
          have ht2 : g2.treeNode = u2.1 := (hguard_ex u2.1 u2.2).choose_spec.1
          have hs1 : g1.slot = slotOf g1.lvl g1.node := (hguard_ex u1.1 u1.2).choose_spec.2.1
          have hs2 : g2.slot = slotOf g2.lvl g2.node := (hguard_ex u2.1 u2.2).choose_spec.2.1
          let x2' : Fin (F.r (g1.lvl.val + 1)) := ⟨g2.node.val, by rw [hlvl]; exact g2.node.isLt⟩
          have hx1s : g1.node ∈ slice g1.lvl :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, show g1.treeNode ∈ M from ht1 ▸ u1.2⟩
          have hx2_eq : internalNode F g1.lvl x2' = g2.treeNode := by
            rcases g1 with ⟨j1, n1, s1, hs1', c1⟩
            rcases g2 with ⟨j2, n2, s2, hs2', c2⟩
            dsimp at hlvl
            subst hlvl
            rfl
          have hx2s : x2' ∈ slice g1.lvl :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hx2_eq, ht2]; exact u2.2⟩
          have hslot_eq : slotOf g1.lvl g1.node = slotOf g1.lvl x2' := by
            apply Fin.ext
            rw [← hs1, hslot, hs2]
            rcases g1 with ⟨j1, n1, s1, hs1', c1⟩
            rcases g2 with ⟨j2, n2, s2, hs2', c2⟩
            dsimp at hlvl
            subst hlvl
            rfl
          have hneq : g1.node = x2' := (hslot_ex g1.lvl).choose_spec.2 _ hx1s _ hx2s hslot_eq
          have hueq : u1.1 = u2.1 := by
            rw [← ht1, ← ht2, ← hx2_eq, ← hneq]; rfl
          exact hqne (by have : u1 = u2 := Subtype.ext hueq; change pickGuard u1 = pickGuard u2; rw [this])
  -- Domination
  · intro v hvS
    cases v with
    | inl ℓ =>
      have hnot : ℓ ∉ Sleaves := fun h => hvS ((hmem_S_inl ℓ).mpr h)
      simp only [Sleaves, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hnot
      obtain ⟨u, huM, hanc⟩ := hnot
      let q := pickGuard ⟨u, huM⟩
      refine ⟨Sum.inr q, (hmem_S_inr q).mpr (Finset.mem_image.mpr ⟨⟨u, huM⟩, Finset.mem_attach _ _, rfl⟩), ?_⟩
      change IsAnc F q.treeNode (leafNode F ℓ)
      rwa [(hguard_ex u huM).choose_spec.1]
    | inr q =>
      let ℓ := firstLeaf F q.treeNode
      have hqcov : q.coversLeaf ℓ := (Finset.mem_filter.mp (firstLeaf_mem F q.treeNode)).2
      by_cases hℓ : ℓ ∈ Sleaves
      · exact ⟨Sum.inl ℓ, (hmem_S_inl ℓ).mpr hℓ, hqcov⟩
      · simp only [Sleaves, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hℓ
        obtain ⟨u, huM, hanc⟩ := hℓ
        let q' := pickGuard ⟨u, huM⟩
        have hq'S : Sum.inr q' ∈ S :=
          (hmem_S_inr q').mpr (Finset.mem_image.mpr ⟨⟨u, huM⟩, Finset.mem_attach _ _, rfl⟩)
        refine ⟨Sum.inr q', hq'S, fun heq => hvS (heq ▸ hq'S), Or.inl ?_⟩
        rw [(hguard_ex u huM).choose_spec.1]
        exact comparable_of_common_desc F hanc hqcov
  -- Disjointness from `D`
  · intro v hvS
    cases v with
    | inl ℓ =>
      have hℓ := (hmem_S_inl ℓ).mp hvS
      intro hℓD
      obtain ⟨u, huM, hanc⟩ := hcov_dmg ℓ hℓD
      exact (Finset.mem_filter.mp hℓ).2 u huM hanc
    | inr q =>
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ((hmem_S_inr q).mp hvS)
      exact (hguard_ex u.1 u.2).choose_spec.2.2

/-- Contrapositive form: a `Repairable` damaged set does not hit `oldGraph F L`. -/
theorem S05_not_hits_of_repairable (F : ForestSpec) (L : SlotLists F) (cap : ℕ → ℕ)
    (D : Finset (OldVert F L))
    (hhall : ∀ j : Fin F.h, RobustHall (F.r (j.val + 1)) (F.K (j.val + 1)) (cap (j.val + 1)) (L j))
    (hrep : Repairable F L cap D) :
    ¬ Hits (oldGraph F L) D := by
  intro hhits
  obtain ⟨S, hS, hdisj⟩ := S05_repair_mis F L cap D hhall hrep
  obtain ⟨v, hvS, hvD⟩ := hhits S hS
  exact hdisj v hvS hvD

end JSP496
