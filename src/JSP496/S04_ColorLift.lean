module

public import JSP496.S03_OldForest
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card

@[expose] public section

/- S04: The `b`-color lift of the unlifted forest graph `F₀` from `PHASE-SEED.md`:
   - `2m` leaf-copy domination bound for any independent set of guard copies,
   - `MIS` full-color lifting from `F₀` to the `b`-lift (for `b ≥ 2`),
   - Packaging into `LeafGuard b (Fintype.card (LiftVert F L b))` with `Valid`,
     exact part sizes, and `CoverBound (2 * m)`. -/

namespace JSP496

open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-- Vertex type of the `b`-color lift: `(old vertex, color in Fin b)`. -/
abbrev LiftVert (F : ForestSpec) (L : SlotLists F) (b : ℕ) := OldVert F L × Fin b

/-- Adjacency of the `b`-color lift:
    - leaf-leaf: never adjacent;
    - leaf-guard: adjacent iff old edge AND equal colors;
    - guard-guard: adjacent iff old edge AND distinct colors. -/
def liftGraph (F : ForestSpec) (L : SlotLists F) (b : ℕ) : SimpleGraph (LiftVert F L b) where
  Adj u v :=
    match u.1, v.1 with
    | Sum.inl _, Sum.inl _ => False
    | Sum.inl ℓ, Sum.inr q => q.coversLeaf ℓ ∧ u.2 = v.2
    | Sum.inr q, Sum.inl ℓ => q.coversLeaf ℓ ∧ u.2 = v.2
    | Sum.inr q1, Sum.inr q2 => (oldGraph F L).Adj (Sum.inr q1) (Sum.inr q2) ∧ u.2 ≠ v.2
  symm := ⟨fun u v h => by
    rcases u with ⟨u1, c1⟩; rcases v with ⟨v1, c2⟩
    cases u1 <;> cases v1
    · exact h
    · exact ⟨h.1, h.2.symm⟩
    · exact ⟨h.1, h.2.symm⟩
    · exact ⟨((oldGraph F L).adj_comm _ _).mp h.1, h.2.symm⟩⟩
  loopless := ⟨fun u => by
    rcases u with ⟨u1, c1⟩
    cases u1 <;> simp⟩

/-- Any independent set of guard copies in the `b`-lift dominates at most `2 * m` leaf copies,
    assuming the old guard coverage bound `(∑ K_j D^j) * b ≤ m`. -/
theorem liftGraph_cover_bound (F : ForestSpec) (L : SlotLists F) (b : ℕ)
    (hcov : (∑ j ∈ Finset.Icc 1 F.h, F.K j * F.D ^ j) * b ≤ F.m)
    (I : Finset (LiftVert F L b))
    (hI : Indep (liftGraph F L b) I)
    (hIg_only : ∀ u ∈ I, ∃ q : Guard F L, ∃ c : Fin b, u = (Sum.inr q, c)) :
    (Finset.univ.filter fun p : Fin F.m × Fin b =>
      ∃ u ∈ I, (liftGraph F L b).Adj u (Sum.inl p.1, p.2)).card ≤ 2 * F.m := by
  let colorsOf : Guard F L → Finset (Fin b) :=
    fun q => Finset.univ.filter fun c => (Sum.inr q, c) ∈ I
  let multi : Finset (Guard F L) := Finset.univ.filter fun q => 2 ≤ (colorsOf q).card
  have hmulti_indep : ∀ q1 ∈ multi, ∀ q2 ∈ multi,
      ¬ (oldGraph F L).Adj (Sum.inr q1) (Sum.inr q2) := by
    intro q1 h1 q2 h2 hadj
    have hc1 : 2 ≤ (colorsOf q1).card := (Finset.mem_filter.mp h1).2
    have hc2 : 2 ≤ (colorsOf q2).card := (Finset.mem_filter.mp h2).2
    obtain ⟨c1, hc1m⟩ := Finset.card_pos.mp (by omega : 0 < (colorsOf q1).card)
    obtain ⟨c2, hc2m, hne⟩ := Finset.exists_mem_ne (by omega : 1 < (colorsOf q2).card) c1
    exact hI (Sum.inr q1, c1) (Finset.mem_filter.mp hc1m).2
      (Sum.inr q2, c2) (Finset.mem_filter.mp hc2m).2 ⟨hadj, hne.symm⟩
  let domC : Fin F.m → Finset (Fin b) :=
    fun ℓ => Finset.univ.filter fun c => ∃ u ∈ I, (liftGraph F L b).Adj u (Sum.inl ℓ, c)
  let badL : Finset (Fin F.m) := Finset.univ.filter fun ℓ => ∃ q ∈ multi, q.coversLeaf ℓ
  have hbad_card : badL.card * b ≤ F.m :=
    (Nat.mul_le_mul_right b (oldGraph_guard_cover_le F L multi hmulti_indep)).trans hcov
  have hnot_bad : ∀ ℓ : Fin F.m, ℓ ∉ badL → (domC ℓ).card ≤ 1 := by
    intro ℓ hℓ
    by_contra hgt
    obtain ⟨c1, hc1, c2, hc2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (domC ℓ).card)
    obtain ⟨u1, hu1I, hadj1⟩ := (Finset.mem_filter.mp hc1).2
    obtain ⟨u2, hu2I, hadj2⟩ := (Finset.mem_filter.mp hc2).2
    obtain ⟨q1, d1, rfl⟩ := hIg_only u1 hu1I
    obtain ⟨q2, d2, rfl⟩ := hIg_only u2 hu2I
    have hq1_cov : q1.coversLeaf ℓ := hadj1.1
    have hd1 : d1 = c1 := hadj1.2
    have hq2_cov : q2.coversLeaf ℓ := hadj2.1
    have hd2 : d2 = c2 := hadj2.2
    subst hd1; subst hd2
    have hqeq : q1 = q2 := by
      by_contra hqne
      have hold : (oldGraph F L).Adj (Sum.inr q1) (Sum.inr q2) :=
        oldGraph_leaf_nbhd_clique F L ℓ (fun h => hqne (Sum.inr.inj h)) hq1_cov hq2_cov
      exact hI (Sum.inr q1, d1) hu1I (Sum.inr q2, d2) hu2I ⟨hold, hne⟩
    subst hqeq
    have h2c : 2 ≤ (colorsOf q1).card := Finset.one_lt_card.mpr
      ⟨d1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1I⟩,
       d2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2I⟩, hne⟩
    exact hℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, q1,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2c⟩, hq1_cov⟩)
  have hsum_eq : (Finset.univ.filter fun p : Fin F.m × Fin b =>
      ∃ u ∈ I, (liftGraph F L b).Adj u (Sum.inl p.1, p.2)).card =
      ∑ ℓ : Fin F.m, (domC ℓ).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩
    · intro p1 _ p2 _ h
      exact Prod.ext (congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h)
    · rintro ⟨ℓ, c⟩ hs
      refine ⟨(ℓ, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2⟩, rfl⟩
  rw [hsum_eq]
  have hle_per : ∀ ℓ : Fin F.m, (domC ℓ).card ≤ 1 + if ℓ ∈ badL then b else 0 := by
    intro ℓ
    by_cases hℓ : ℓ ∈ badL
    · have : (domC ℓ).card ≤ b := by simpa using Finset.card_le_univ (domC ℓ)
      simp [hℓ]; omega
    · simp [hℓ, hnot_bad ℓ hℓ]
  calc ∑ ℓ : Fin F.m, (domC ℓ).card
      ≤ ∑ ℓ : Fin F.m, (1 + if ℓ ∈ badL then b else 0) :=
        Finset.sum_le_sum fun ℓ _ => hle_per ℓ
    _ = (∑ _ℓ : Fin F.m, 1) + ∑ ℓ : Fin F.m, (if ℓ ∈ badL then b else 0) :=
        Finset.sum_add_distrib
    _ = F.m + badL.card * b := by simp
    _ ≤ 2 * F.m := by omega

/-- Full-color lift of an old `MIS` is an `MIS` of the `b`-lift (for `b ≥ 2`). -/
theorem liftGraph_mis_lift (F : ForestSpec) (L : SlotLists F) (b : ℕ) (hb : 2 ≤ b)
    (S : Finset (OldVert F L)) (hS : MIS (oldGraph F L) S) :
    MIS (liftGraph F L b) (S ×ˢ (Finset.univ : Finset (Fin b))) := by
  refine ⟨?_, ?_⟩
  · intro u hu v hv hadj
    have huS : u.1 ∈ S := (Finset.mem_product.mp hu).1
    have hvS : v.1 ∈ S := (Finset.mem_product.mp hv).1
    have hold : (oldGraph F L).Adj u.1 v.1 := by
      rcases u with ⟨u1, c1⟩; rcases v with ⟨v1, c2⟩
      cases u1 <;> cases v1
      · exact hadj
      · exact hadj.1
      · exact hadj.1
      · exact hadj.1
    exact hS.1 u.1 huS v.1 hvS hold
  · rintro ⟨v, c⟩ hvc
    have hvS : v ∉ S := fun h => hvc (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩)
    obtain ⟨u, huS, hadj⟩ := hS.2 v hvS
    cases u with
    | inl ℓ =>
      cases v with
      | inl _ => cases hadj
      | inr q =>
        exact ⟨(Sum.inl ℓ, c), Finset.mem_product.mpr ⟨huS, Finset.mem_univ _⟩, ⟨hadj, rfl⟩⟩
    | inr q1 =>
      cases v with
      | inl ℓ =>
        exact ⟨(Sum.inr q1, c), Finset.mem_product.mpr ⟨huS, Finset.mem_univ _⟩, ⟨hadj, rfl⟩⟩
      | inr q2 =>
        obtain ⟨c', _, hne⟩ := Finset.exists_mem_ne (s := (Finset.univ : Finset (Fin b)))
          (by simpa using (show 1 < b by omega)) c
        exact ⟨(Sum.inr q1, c'), Finset.mem_product.mpr ⟨huS, Finset.mem_univ _⟩, ⟨hadj, hne⟩⟩

/-- Projection of pinned vertices in the `b`-lift to damaged old vertices. -/
noncomputable def damagedOfLift {F : ForestSpec} {L : SlotLists F} {b : ℕ}
    (T : Finset (LiftVert F L b)) : Finset (OldVert F L) :=
  Finset.univ.filter fun v => ∃ c : Fin b, (v, c) ∈ T

theorem hits_damaged_of_hits_lift (F : ForestSpec) (L : SlotLists F) (b : ℕ) (hb : 2 ≤ b)
    (T : Finset (LiftVert F L b)) (hT : Hits (liftGraph F L b) T) :
    Hits (oldGraph F L) (damagedOfLift T) := by
  intro S hS
  obtain ⟨⟨v, c⟩, hvS, hvT⟩ := hT (S ×ˢ Finset.univ) (liftGraph_mis_lift F L b hb S hS)
  exact ⟨v, (Finset.mem_product.mp hvS).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hvT⟩⟩

/-- Number of vertices in the `b`-lift. -/
noncomputable def liftCard (F : ForestSpec) (L : SlotLists F) (b : ℕ) : ℕ :=
  Fintype.card (LiftVert F L b)

/-- Canonical `Fin`-indexing of `LiftVert F L b`. -/
noncomputable def liftEquiv (F : ForestSpec) (L : SlotLists F) (b : ℕ) :
    LiftVert F L b ≃ Fin (liftCard F L b) :=
  Fintype.equivFin (LiftVert F L b)

/-- Package the `b`-lift as a `LeafGuard b (liftCard F L b)`. -/
noncomputable def liftLeafGuard (F : ForestSpec) (L : SlotLists F) (b : ℕ) :
    LeafGuard b (liftCard F L b) :=
  let e := liftEquiv F L b
  { graph :=
      { Adj := fun x y => (liftGraph F L b).Adj (e.symm x) (e.symm y)
        symm := ⟨fun _ _ h => ((liftGraph F L b).adj_comm _ _).mp h⟩
        loopless := ⟨fun x => (liftGraph F L b).loopless.irrefl (e.symm x)⟩ }
    leaves := Finset.univ.filter fun x => (e.symm x).1.isLeft
    color := fun x => (e.symm x).2 }

theorem liftLeafGuard_valid (F : ForestSpec) (L : SlotLists F) (b : ℕ) :
    (liftLeafGuard F L b).Valid := by
  let e := liftEquiv F L b
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hadj
    have hxl := (Finset.mem_filter.mp hx).2
    have hyl := (Finset.mem_filter.mp hy).2
    rcases hx' : e.symm x with ⟨u1, c1⟩
    rcases hy' : e.symm y with ⟨v1, c2⟩
    rw [hx'] at hxl; rw [hy'] at hyl
    cases u1 <;> cases v1 <;> simp at hxl hyl
    change (liftGraph F L b).Adj (e.symm x) (e.symm y) at hadj
    rw [hx', hy'] at hadj
    exact hadj
  · intro j x hx y hy hadj
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    have hxl : ¬ (e.symm x).1.isLeft := by simpa [liftLeafGuard] using hx'.1
    have hyl : ¬ (e.symm y).1.isLeft := by simpa [liftLeafGuard] using hy'.1
    have hxc : (e.symm x).2 = j := hx'.2
    have hyc : (e.symm y).2 = j := hy'.2
    rcases hxe : e.symm x with ⟨u1, c1⟩
    rcases hye : e.symm y with ⟨v1, c2⟩
    rw [hxe] at hxl hxc; rw [hye] at hyl hyc
    cases u1 <;> cases v1 <;> simp at hxl hyl
    change (liftGraph F L b).Adj (e.symm x) (e.symm y) at hadj
    rw [hxe, hye] at hadj
    exact hadj.2 (hxc.trans hyc.symm)
  · intro u v hu hv hadj
    have hul : ¬ (e.symm u).1.isLeft := by simpa [liftLeafGuard] using hu
    have hvl : (e.symm v).1.isLeft := by simpa [liftLeafGuard] using hv
    rcases hue : e.symm u with ⟨u1, c1⟩
    rcases hve : e.symm v with ⟨v1, c2⟩
    rw [hue] at hul; rw [hve] at hvl
    cases u1 <;> cases v1 <;> simp at hul hvl
    change (liftGraph F L b).Adj (e.symm u) (e.symm v) at hadj
    rw [hue, hve] at hadj
    simpa [liftLeafGuard, e, hue, hve] using hadj.2

theorem liftLeafGuard_leaves_card (F : ForestSpec) (L : SlotLists F) (b : ℕ) :
    (liftLeafGuard F L b).leaves.card = b * F.m := by
  let e := liftEquiv F L b
  have hbij : (liftLeafGuard F L b).leaves.card =
      (Finset.univ : Finset (Fin F.m × Fin b)).card := by
    refine Finset.card_bij
      (fun x _ => (match (e.symm x).1 with | Sum.inl ℓ => ℓ | Sum.inr _ => ⟨0, F.m_pos⟩,
        (e.symm x).2)) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x hx y hy hxy
      have hxl : (e.symm x).1.isLeft := (Finset.mem_filter.mp hx).2
      have hyl : (e.symm y).1.isLeft := (Finset.mem_filter.mp hy).2
      rcases hxe : e.symm x with ⟨u1, c1⟩
      rcases hye : e.symm y with ⟨v1, c2⟩
      rw [hxe] at hxl; rw [hye] at hyl
      cases u1 <;> cases v1 <;> simp at hxl hyl
      simp only [hxe, hye] at hxy
      have h1 := congrArg Prod.fst hxy
      have h2 := congrArg Prod.snd hxy
      dsimp at h1 h2; subst h1; subst h2
      exact e.symm.injective (hxe.trans hye.symm)
    · rintro ⟨ℓ, c⟩ _
      refine ⟨e (Sum.inl ℓ, c), ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [e]⟩
      · simp [e]
  rw [hbij]; simp [mul_comm]

theorem liftLeafGuard_leafColor_card (F : ForestSpec) (L : SlotLists F) (b : ℕ) (j : Fin b) :
    ((liftLeafGuard F L b).leafColor j).card = F.m := by
  let e := liftEquiv F L b
  have hbij : ((liftLeafGuard F L b).leafColor j).card = (Finset.univ : Finset (Fin F.m)).card := by
    refine Finset.card_bij
      (fun x _ => match (e.symm x).1 with | Sum.inl ℓ => ℓ | Sum.inr _ => ⟨0, F.m_pos⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x hx y hy hxy
      have hx' := Finset.mem_filter.mp hx
      have hy' := Finset.mem_filter.mp hy
      have hxl : (e.symm x).1.isLeft := (Finset.mem_filter.mp hx'.1).2
      have hyl : (e.symm y).1.isLeft := (Finset.mem_filter.mp hy'.1).2
      have hxc : (e.symm x).2 = j := hx'.2
      have hyc : (e.symm y).2 = j := hy'.2
      rcases hxe : e.symm x with ⟨u1, c1⟩
      rcases hye : e.symm y with ⟨v1, c2⟩
      rw [hxe] at hxl hxc; rw [hye] at hyl hyc
      cases u1 <;> cases v1 <;> simp at hxl hyl
      simp only [hxe, hye] at hxy
      dsimp at hxy hxc hyc; subst hxy
      exact e.symm.injective (by rw [hxe, hye, hxc, hyc])
    · intro ℓ _
      refine ⟨e (Sum.inl ℓ, j), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨?_, by simp [liftLeafGuard, e]⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [e]⟩
      · simp [e]
  simpa using hbij

theorem liftLeafGuard_guardColor_card (F : ForestSpec) (L : SlotLists F) (b : ℕ)
    (hL : ∀ i x, (L i x).card = 16) (j : Fin b) :
    ((liftLeafGuard F L b).guardColor j).card = F.guardCount := by
  let e := liftEquiv F L b
  have hbij : ((liftLeafGuard F L b).guardColor j).card =
      (Finset.univ : Finset (Guard F L)).card := by
    symm
    refine Finset.card_bij (fun q _ => e (Sum.inr q, j)) ?_ ?_ ?_
    · intro q _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [liftLeafGuard, e],
        by simp [liftLeafGuard, e]⟩
    · intro q1 _ q2 _ h
      exact Sum.inr.inj (congrArg Prod.fst (e.injective h))
    · intro x hx
      have hnl : ¬ (e.symm x).1.isLeft := by
        simpa [LeafGuard.guardColor, liftLeafGuard, e] using (Finset.mem_filter.mp hx).2.1
      have hxc : (e.symm x).2 = j := (Finset.mem_filter.mp hx).2.2
      rcases hxe : e.symm x with ⟨u1, c⟩
      rw [hxe] at hnl hxc
      cases u1 with
      | inl _ => simp at hnl
      | inr q =>
        refine ⟨q, Finset.mem_univ _, ?_⟩
        dsimp at hxc; exact e.symm.injective (by simp [e, hxe, hxc])
  rw [hbij, Finset.card_univ, card_guard F L hL]

theorem liftLeafGuard_coverBound (F : ForestSpec) (L : SlotLists F) (b : ℕ)
    (hcov : (∑ j ∈ Finset.Icc 1 F.h, F.K j * F.D ^ j) * b ≤ F.m) :
    (liftLeafGuard F L b).CoverBound (2 * (F.m : ℝ)) := by
  let e := liftEquiv F L b
  intro I hI hIg
  let I' : Finset (LiftVert F L b) := I.map e.symm.toEmbedding
  have hI' : Indep (liftGraph F L b) I' := by
    intro u hu v hv hadj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
    exact hI x hx y hy hadj
  have hI'g : ∀ u ∈ I', ∃ q : Guard F L, ∃ c : Fin b, u = (Sum.inr q, c) := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
    have hnl : ¬ (e.symm x).1.isLeft := by
      simpa [liftLeafGuard, e] using hIg x hx
    rcases hxe : e.symm x with ⟨u1, c⟩
    rw [hxe] at hnl
    cases u1 with
    | inl _ => simp at hnl
    | inr q => exact ⟨q, c, rfl⟩
  have hbd := liftGraph_cover_bound F L b hcov I' hI' hI'g
  have hcard : ((liftLeafGuard F L b).dominated I).card ≤
      (Finset.univ.filter fun p : Fin F.m × Fin b =>
        ∃ u ∈ I', (liftGraph F L b).Adj u (Sum.inl p.1, p.2)).card := by
    refine Finset.card_le_card_of_injOn
      (fun x => (match (e.symm x).1 with | Sum.inl ℓ => ℓ | Sum.inr _ => ⟨0, F.m_pos⟩,
        (e.symm x).2)) ?_ ?_
    · intro x hx
      obtain ⟨hxL, u, huI, huv⟩ := Finset.mem_filter.mp hx
      have hxl : (e.symm x).1.isLeft := (Finset.mem_filter.mp hxL).2
      rcases hxe : e.symm x with ⟨u1, c⟩
      rw [hxe] at hxl
      cases u1 with
      | inr _ => simp at hxl
      | inl ℓ =>
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.symm u,
          Finset.mem_map.mpr ⟨u, huI, rfl⟩, ?_⟩
        change (liftGraph F L b).Adj (e.symm u) (e.symm x) at huv
        simpa [hxe] using huv
    · intro x hx y hy hxy
      have hxl : (e.symm x).1.isLeft := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      have hyl : (e.symm y).1.isLeft := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
      rcases hxe : e.symm x with ⟨u1, c1⟩
      rcases hye : e.symm y with ⟨v1, c2⟩
      rw [hxe] at hxl; rw [hye] at hyl
      cases u1 <;> cases v1 <;> simp at hxl hyl
      simp only [hxe, hye] at hxy
      have h1 := congrArg Prod.fst hxy
      have h2 := congrArg Prod.snd hxy
      dsimp at h1 h2; subst h1; subst h2
      exact e.symm.injective (hxe.trans hye.symm)
  exact_mod_cast hcard.trans hbd

/-- Transport of `Hits` along `liftEquiv` from `liftLeafGuard` to `liftGraph`. -/
theorem hits_liftLeafGuard_iff (F : ForestSpec) (L : SlotLists F) (b : ℕ)
    (T : Finset (Fin (liftCard F L b))) :
    Hits (liftLeafGuard F L b).graph T ↔
      Hits (liftGraph F L b) (T.map (liftEquiv F L b).symm.toEmbedding) := by
  let e := liftEquiv F L b
  have he : ∀ u v, (liftLeafGuard F L b).graph.Adj (e u) (e v) ↔ (liftGraph F L b).Adj u v := by
    intro u v; simp [liftLeafGuard, e]
  constructor
  · intro hT S hS
    obtain ⟨x, hxS, hxT⟩ := hT (S.map e.toEmbedding) ((mis_map_equiv _ e _ he S).mp hS)
    obtain ⟨u, huS, rfl⟩ := Finset.mem_map.mp hxS
    exact ⟨u, huS, Finset.mem_map.mpr ⟨e u, hxT, by simp [e]⟩⟩
  · intro hT S hS
    let S' := S.map e.symm.toEmbedding
    have hS'eq : S'.map e.toEmbedding = S := by ext x; simp [S']
    have hS' : MIS (liftGraph F L b) S' := (mis_map_equiv _ e _ he S').mpr (by rwa [hS'eq])
    obtain ⟨u, huS', huT'⟩ := hT S' hS'
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_map.mp huS'
    obtain ⟨y, hyT, hyx⟩ := Finset.mem_map.mp huT'
    exact ⟨x, hxS, e.symm.injective hyx ▸ hyT⟩

end JSP496
