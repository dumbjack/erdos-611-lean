module

public import JSP496.Basic
public import JSP496.S01_ForestParams
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Fin

@[expose] public section

/- S03: The unlifted forest-and-guard graph `F₀` from `PHASE-SEED.md`,
   its tree ancestry API, leaf-neighborhood clique property, guard-count identity,
   and independent-guard leaf-coverage bound `≤ ∑ K_j D^j`. -/

namespace JSP496

open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-- Abstract parameters of a full `D`-ary forest of `R` trees of height `h`
    with per-level slot pool sizes `K j` and guard multiplicities `w j`. -/
structure ForestSpec where
  D : ℕ
  h : ℕ
  R : ℕ
  hD : 0 < D
  hR : 0 < R
  K : ℕ → ℕ
  w : ℕ → ℕ

namespace ForestSpec

/-- Number of leaves `m = R * D^h`. -/
def m (F : ForestSpec) : ℕ := F.R * F.D ^ F.h

/-- Number of nodes at level `j` (leaves are level `0`, roots are level `h`). -/
def r (F : ForestSpec) (j : ℕ) : ℕ := F.R * F.D ^ (F.h - j)

theorem m_pos (F : ForestSpec) : 0 < F.m :=
  Nat.mul_pos F.hR (pow_pos F.hD F.h)

theorem r_pos (F : ForestSpec) (j : ℕ) : 0 < F.r j :=
  Nat.mul_pos F.hR (pow_pos F.hD (F.h - j))

theorem r_zero (F : ForestSpec) : F.r 0 = F.m := rfl

theorem r_top (F : ForestSpec) : F.r F.h = F.R := by simp [r]

theorem r_mul_D_pow (F : ForestSpec) {j : ℕ} (hj : j ≤ F.h) : F.r j * F.D ^ j = F.m := by
  simp only [r, m, mul_assoc, ← pow_add, Nat.sub_add_cancel hj]

theorem r_eq_mul_pow (F : ForestSpec) {j k : ℕ} (hjk : j ≤ k) (hkh : k ≤ F.h) :
    F.r j = F.r k * F.D ^ (k - j) := by
  simp only [r, mul_assoc, ← pow_add, show F.h - k + (k - j) = F.h - j by omega]

theorem sum_fin_h_eq_Icc (h : ℕ) (f : ℕ → ℕ) :
    (∑ j : Fin h, f (j.val + 1)) = ∑ j ∈ Finset.Icc 1 h, f j := by
  refine Finset.sum_bij (fun (j : Fin h) _ => j.val + 1) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩
  · intro a _ b _ hab; exact Fin.ext (by omega)
  · intro y hy
    obtain ⟨hy1, hyh⟩ := Finset.mem_Icc.mp hy
    exact ⟨⟨y - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  · intro _ _; rfl

/-- Total number of guards `16 * ∑_{j=1}^h r_j w_j`. -/
def guardCount (F : ForestSpec) : ℕ :=
  16 * ∑ j ∈ Finset.Icc 1 F.h, F.r j * F.w j

/-- Build a `ForestSpec` from an S01 `ForestParams`. -/
def ofParams {b : ℕ} {z : ℝ} (P : ForestParams b z) : ForestSpec where
  D := b ^ 6
  h := P.h
  R := P.R
  hD := pow_pos (lt_of_lt_of_le (by norm_num) P.hb) 6
  hR := P.R_pos
  K := P.K
  w := P.w

@[simp] theorem ofParams_D {b : ℕ} {z : ℝ} (P : ForestParams b z) : (ofParams P).D = b ^ 6 := rfl
@[simp] theorem ofParams_h {b : ℕ} {z : ℝ} (P : ForestParams b z) : (ofParams P).h = P.h := rfl
@[simp] theorem ofParams_R {b : ℕ} {z : ℝ} (P : ForestParams b z) : (ofParams P).R = P.R := rfl
@[simp] theorem ofParams_m {b : ℕ} {z : ℝ} (P : ForestParams b z) : (ofParams P).m = P.m := rfl
@[simp] theorem ofParams_r {b : ℕ} {z : ℝ} (P : ForestParams b z) (j : ℕ) :
    (ofParams P).r j = P.r j := rfl
@[simp] theorem ofParams_K {b : ℕ} {z : ℝ} (P : ForestParams b z) (j : ℕ) :
    (ofParams P).K j = P.K j := rfl
@[simp] theorem ofParams_w {b : ℕ} {z : ℝ} (P : ForestParams b z) (j : ℕ) :
    (ofParams P).w j = P.w j := rfl
@[simp] theorem ofParams_guardCount {b : ℕ} {z : ℝ} (P : ForestParams b z) :
    (ofParams P).guardCount = P.g := rfl

end ForestSpec

/-- A node of the forest at level `lvl ∈ {0, ..., h}` (leaves at `0`, roots at `h`). -/
abbrev TreeNode (F : ForestSpec) := (j : Fin (F.h + 1)) × Fin (F.r j.val)

/-- View a leaf `ℓ : Fin F.m` as a level-`0` `TreeNode`. -/
def leafNode (F : ForestSpec) (ℓ : Fin F.m) : TreeNode F :=
  ⟨⟨0, Nat.succ_pos _⟩, ℓ⟩

/-- View an internal node `(j, x)` (`j : Fin F.h`, level `j + 1`) as a `TreeNode`. -/
def internalNode (F : ForestSpec) (j : Fin F.h) (x : Fin (F.r (j.val + 1))) : TreeNode F :=
  ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, x⟩

/-- The unique ancestor of `v` at level `k` (`v.1 ≤ k ≤ h`). -/
def anc (F : ForestSpec) (v : TreeNode F) (k : ℕ) (hvk : v.1.val ≤ k) (hkh : k ≤ F.h) :
    TreeNode F :=
  ⟨⟨k, Nat.lt_succ_of_le hkh⟩,
    ⟨v.2.val / F.D ^ (k - v.1.val), by
      have hpos : 0 < F.D ^ (k - v.1.val) := pow_pos F.hD _
      rw [Nat.div_lt_iff_lt_mul hpos, ← F.r_eq_mul_pow hvk hkh]
      exact v.2.isLt⟩⟩

/-- `IsAnc F u v` means `u` is an ancestor of `v` (including `u = v`). -/
def IsAnc (F : ForestSpec) (u v : TreeNode F) : Prop :=
  v.1.val ≤ u.1.val ∧ v.2.val / F.D ^ (u.1.val - v.1.val) = u.2.val

instance instDecidableIsAnc (F : ForestSpec) (u v : TreeNode F) : Decidable (IsAnc F u v) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem isAnc_refl (F : ForestSpec) (u : TreeNode F) : IsAnc F u u := by
  simp [IsAnc]

theorem isAnc_trans (F : ForestSpec) {u v w : TreeNode F}
    (huv : IsAnc F u v) (hvw : IsAnc F v w) : IsAnc F u w := by
  refine ⟨hvw.1.trans huv.1, ?_⟩
  rw [← huv.2, ← hvw.2, Nat.div_div_eq_div_mul, ← pow_add,
    show v.1.val - w.1.val + (u.1.val - v.1.val) = u.1.val - w.1.val by have := huv.1; have := hvw.1; omega]

theorem isAnc_antisymm (F : ForestSpec) {u v : TreeNode F}
    (huv : IsAnc F u v) (hvu : IsAnc F v u) : u = v := by
  rcases u with ⟨⟨i, hi⟩, x⟩
  rcases v with ⟨⟨j, hj⟩, y⟩
  have hij : i = j := by simp [IsAnc] at huv hvu; omega
  subst hij
  simp [IsAnc] at huv
  exact Sigma.ext rfl (heq_of_eq (Fin.ext huv.symm))

theorem isAnc_anc (F : ForestSpec) (v : TreeNode F) (k : ℕ) (hvk : v.1.val ≤ k) (hkh : k ≤ F.h) :
    IsAnc F (anc F v k hvk hkh) v :=
  ⟨hvk, rfl⟩

/-- Two ancestors of a common descendant are comparable, ordered by level. -/
theorem isAnc_of_common_desc (F : ForestSpec) {u1 u2 v : TreeNode F}
    (h1 : IsAnc F u1 v) (h2 : IsAnc F u2 v) (hlvl : u1.1.val ≤ u2.1.val) :
    IsAnc F u2 u1 := by
  refine ⟨hlvl, ?_⟩
  rw [← h1.2, Nat.div_div_eq_div_mul, ← pow_add,
    show u1.1.val - v.1.val + (u2.1.val - u1.1.val) = u2.1.val - v.1.val by have := h1.1; have := h2.1; omega, h2.2]

theorem isAnc_eq_of_eq_lvl (F : ForestSpec) {u1 u2 v : TreeNode F}
    (h1 : IsAnc F u1 v) (h2 : IsAnc F u2 v) (hlvl : u1.1 = u2.1) : u1 = u2 :=
  isAnc_antisymm F
    (isAnc_of_common_desc F h2 h1 (by simp [hlvl]))
    (isAnc_of_common_desc F h1 h2 (by simp [hlvl]))

/-- Two tree nodes are comparable in the ancestry order. -/
def Comparable (F : ForestSpec) (u v : TreeNode F) : Prop :=
  IsAnc F u v ∨ IsAnc F v u

theorem comparable_refl (F : ForestSpec) (u : TreeNode F) : Comparable F u u :=
  Or.inl (isAnc_refl F u)

theorem comparable_symm (F : ForestSpec) {u v : TreeNode F} (h : Comparable F u v) :
    Comparable F v u := h.symm

theorem comparable_of_common_desc (F : ForestSpec) {u1 u2 v : TreeNode F}
    (h1 : IsAnc F u1 v) (h2 : IsAnc F u2 v) : Comparable F u1 u2 := by
  rcases le_total u1.1.val u2.1.val with hle | hle
  · exact Or.inr (isAnc_of_common_desc F h1 h2 hle)
  · exact Or.inl (isAnc_of_common_desc F h2 h1 hle)

/-- Leaves below a tree node `u`. -/
def leavesBelow (F : ForestSpec) (u : TreeNode F) : Finset (Fin F.m) :=
  Finset.univ.filter fun ℓ => IsAnc F u (leafNode F ℓ)

theorem mem_leavesBelow_iff (F : ForestSpec) (u : TreeNode F) (ℓ : Fin F.m) :
    ℓ ∈ leavesBelow F u ↔ ℓ.val / F.D ^ u.1.val = u.2.val := by
  simp [leavesBelow, IsAnc, leafNode]

/-- A canonical descendant leaf of `u`. -/
def firstLeaf (F : ForestSpec) (u : TreeNode F) : Fin F.m :=
  ⟨u.2.val * F.D ^ u.1.val, by
    have hlt := u.2.isLt
    have hmul := Nat.mul_lt_mul_of_pos_right hlt (pow_pos F.hD u.1.val)
    rwa [F.r_mul_D_pow (Nat.lt_succ_iff.mp u.1.isLt)] at hmul⟩

theorem firstLeaf_mem (F : ForestSpec) (u : TreeNode F) : firstLeaf F u ∈ leavesBelow F u := by
  rw [mem_leavesBelow_iff]
  exact Nat.mul_div_cancel _ (pow_pos F.hD u.1.val)

theorem leavesBelow_mono (F : ForestSpec) {u v : TreeNode F} (huv : IsAnc F u v) :
    leavesBelow F v ⊆ leavesBelow F u := fun _ hℓ =>
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, isAnc_trans F huv (Finset.mem_filter.mp hℓ).2⟩

theorem card_leavesBelow (F : ForestSpec) (u : TreeNode F) :
    (leavesBelow F u).card = F.D ^ u.1.val := by
  have hpos : 0 < F.D ^ u.1.val := pow_pos F.hD u.1.val
  have heq : (leavesBelow F u).card = (Finset.univ : Finset (Fin (F.D ^ u.1.val))).card := by
    refine Finset.card_bij
      (fun ℓ _ => ⟨ℓ.val % F.D ^ u.1.val, Nat.mod_lt _ hpos⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb hab
      have ha' := (mem_leavesBelow_iff F u a).mp ha
      have hb' := (mem_leavesBelow_iff F u b).mp hb
      have hmod : a.val % F.D ^ u.1.val = b.val % F.D ^ u.1.val := by simpa using congrArg Fin.val hab
      have hda := Nat.div_add_mod a.val (F.D ^ u.1.val)
      have hdb := Nat.div_add_mod b.val (F.D ^ u.1.val)
      exact Fin.ext (by rw [← hda, ← hdb, ha', hb', hmod])
    · intro t _
      have hlt : u.2.val * F.D ^ u.1.val + t.val < F.m := by
        have h1 : (u.2.val + 1) * F.D ^ u.1.val ≤ F.r u.1.val * F.D ^ u.1.val :=
          Nat.mul_le_mul_right _ u.2.isLt
        rw [F.r_mul_D_pow (Nat.lt_succ_iff.mp u.1.isLt), add_mul, one_mul] at h1
        omega
      refine ⟨⟨u.2.val * F.D ^ u.1.val + t.val, hlt⟩, ?_, ?_⟩
      · rw [mem_leavesBelow_iff]
        dsimp; rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt t.isLt, add_zero]
      · exact Fin.ext (by simp [Nat.mod_eq_of_lt t.isLt])
  simpa using heq

/-- Per-level slot list assignment on all internal nodes (`j : Fin F.h` represents level `j + 1`). -/
abbrev SlotLists (F : ForestSpec) :=
  (j : Fin F.h) → Fin (F.r (j.val + 1)) → Finset (Fin (F.K (j.val + 1)))

/-- A physical guard vertex of `F₀`: distinguished by `(level, node, listed slot, copy)`. -/
@[ext]
structure Guard (F : ForestSpec) (L : SlotLists F) where
  lvl : Fin F.h
  node : Fin (F.r (lvl.val + 1))
  slot : Fin (F.K (lvl.val + 1))
  hslot : slot ∈ L lvl node
  copy : Fin (F.w (lvl.val + 1))

def Guard.treeNode {F : ForestSpec} {L : SlotLists F} (q : Guard F L) : TreeNode F :=
  internalNode F q.lvl q.node

def Guard.coversLeaf {F : ForestSpec} {L : SlotLists F} (q : Guard F L) (ℓ : Fin F.m) : Prop :=
  IsAnc F q.treeNode (leafNode F ℓ)

def Guard.equivSigma (F : ForestSpec) (L : SlotLists F) :
    Guard F L ≃
      Σ (j : Fin F.h) (x : Fin (F.r (j.val + 1)))
        (_ : {s : Fin (F.K (j.val + 1)) // s ∈ L j x}), Fin (F.w (j.val + 1)) where
  toFun q := ⟨q.lvl, q.node, ⟨q.slot, q.hslot⟩, q.copy⟩
  invFun t := ⟨t.1, t.2.1, t.2.2.1.1, t.2.2.1.2, t.2.2.2⟩
  left_inv q := by cases q; rfl
  right_inv t := by rcases t with ⟨j, x, ⟨s, hs⟩, c⟩; rfl

noncomputable instance instFintypeGuard (F : ForestSpec) (L : SlotLists F) :
    Fintype (Guard F L) :=
  Fintype.ofEquiv _ (Guard.equivSigma F L).symm

theorem card_guard (F : ForestSpec) (L : SlotLists F)
    (hL : ∀ j x, (L j x).card = 16) :
    Fintype.card (Guard F L) = F.guardCount := by
  classical
  rw [Fintype.card_congr (Guard.equivSigma F L)]
  rw [Fintype.card_sigma]
  rw [ForestSpec.guardCount, ← ForestSpec.sum_fin_h_eq_Icc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.card_sigma]
  have hinner : ∀ x : Fin (F.r (j.val + 1)),
      Fintype.card (Σ _ : {s : Fin (F.K (j.val + 1)) // s ∈ L j x}, Fin (F.w (j.val + 1))) =
        16 * F.w (j.val + 1) := by
    intro x
    rw [Fintype.card_sigma]
    simp [hL j x]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Vertices of the unlifted forest graph `F₀`: leaves (`inl`) and guards (`inr`). -/
abbrev OldVert (F : ForestSpec) (L : SlotLists F) := Fin F.m ⊕ Guard F L

/-- Adjacency of the unlifted forest graph `F₀`. -/
def oldGraph (F : ForestSpec) (L : SlotLists F) : SimpleGraph (OldVert F L) where
  Adj u v :=
    match u, v with
    | Sum.inl _, Sum.inl _ => False
    | Sum.inl ℓ, Sum.inr q => q.coversLeaf ℓ
    | Sum.inr q, Sum.inl ℓ => q.coversLeaf ℓ
    | Sum.inr q1, Sum.inr q2 =>
        q1 ≠ q2 ∧ (Comparable F q1.treeNode q2.treeNode ∨
          (q1.lvl = q2.lvl ∧ q1.slot.val = q2.slot.val))
  symm := ⟨fun u v h => by
    cases u <;> cases v
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.imp (comparable_symm F) (fun hs => ⟨hs.1.symm, hs.2.symm⟩)⟩⟩
  loopless := ⟨fun u => by cases u <;> simp⟩

def oldLeaves (F : ForestSpec) (L : SlotLists F) : Finset (OldVert F L) :=
  Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩

@[simp] theorem mem_oldLeaves_iff (F : ForestSpec) (L : SlotLists F) (v : OldVert F L) :
    v ∈ oldLeaves F L ↔ ∃ ℓ : Fin F.m, v = Sum.inl ℓ := by
  simp [oldLeaves, eq_comm]

theorem card_oldLeaves (F : ForestSpec) (L : SlotLists F) :
    (oldLeaves F L).card = F.m := by
  simp [oldLeaves]

/-- The leaves of `F₀` form an independent set. -/
theorem oldGraph_leaves_indep (F : ForestSpec) (L : SlotLists F) :
    Indep (oldGraph F L) (oldLeaves F L) := by
  intro u hu v hv
  obtain ⟨ℓ1, rfl⟩ := (mem_oldLeaves_iff F L u).mp hu
  obtain ⟨ℓ2, rfl⟩ := (mem_oldLeaves_iff F L v).mp hv
  simp [oldGraph]

/-- Every leaf's open neighborhood in `F₀` is a clique. -/
theorem oldGraph_leaf_nbhd_clique (F : ForestSpec) (L : SlotLists F) (ℓ : Fin F.m)
    {x y : OldVert F L} (hxy : x ≠ y)
    (hx : (oldGraph F L).Adj (Sum.inl ℓ) x)
    (hy : (oldGraph F L).Adj (Sum.inl ℓ) y) :
    (oldGraph F L).Adj x y := by
  cases x with
  | inl _ => cases hx
  | inr q1 =>
    cases y with
    | inl _ => cases hy
    | inr q2 =>
      refine ⟨fun h => hxy (congrArg Sum.inr h), Or.inl ?_⟩
      exact comparable_of_common_desc F hx hy

/-- Any independent set of guards in `F₀` uses each `(level, slot)` at most once,
    hence covers at most `∑_{j=1}^h K_j D^j` leaves. -/
theorem oldGraph_guard_cover_le (F : ForestSpec) (L : SlotLists F)
    (I : Finset (Guard F L))
    (hI : ∀ q1 ∈ I, ∀ q2 ∈ I, ¬ (oldGraph F L).Adj (Sum.inr q1) (Sum.inr q2)) :
    (Finset.univ.filter fun ℓ : Fin F.m => ∃ q ∈ I, q.coversLeaf ℓ).card ≤
      ∑ j ∈ Finset.Icc 1 F.h, F.K j * F.D ^ j := by
  classical
  let key : Guard F L → (j : Fin F.h) × Fin (F.K (j.val + 1)) := fun q => ⟨q.lvl, q.slot⟩
  have hkey_inj : Set.InjOn key (I : Set (Guard F L)) := by
    intro q1 h1 q2 h2 hEq
    by_contra hne
    have hl : q1.lvl = q2.lvl := congrArg Sigma.fst hEq
    have hs : q1.slot.val = q2.slot.val := by
      have := congrArg (fun p : (j : Fin F.h) × Fin (F.K (j.val + 1)) => p.2.val) hEq
      exact this
    exact hI q1 h1 q2 h2 ⟨hne, Or.inr ⟨hl, hs⟩⟩
  have hsub : (Finset.univ.filter fun ℓ : Fin F.m => ∃ q ∈ I, q.coversLeaf ℓ) ⊆
      I.biUnion (fun q => leavesBelow F q.treeNode) := by
    intro ℓ hℓ
    obtain ⟨q, hqI, hqc⟩ := (Finset.mem_filter.mp hℓ).2
    exact Finset.mem_biUnion.mpr ⟨q, hqI, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqc⟩⟩
  let wt : ((j : Fin F.h) × Fin (F.K (j.val + 1))) → ℕ := fun p => F.D ^ (p.1.val + 1)
  calc (Finset.univ.filter fun ℓ : Fin F.m => ∃ q ∈ I, q.coversLeaf ℓ).card
      ≤ (I.biUnion (fun q => leavesBelow F q.treeNode)).card := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ I, (leavesBelow F q.treeNode).card := Finset.card_biUnion_le
    _ = ∑ q ∈ I, wt (key q) := by
        apply Finset.sum_congr rfl
        intro q _; exact card_leavesBelow F q.treeNode
    _ = ∑ p ∈ I.image key, wt p := (Finset.sum_image hkey_inj).symm
    _ ≤ ∑ p : (j : Fin F.h) × Fin (F.K (j.val + 1)), wt p :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = ∑ j : Fin F.h, F.K (j.val + 1) * F.D ^ (j.val + 1) := by
        simp [wt, Fintype.sum_sigma, Finset.sum_const, smul_eq_mul]
    _ = ∑ j ∈ Finset.Icc 1 F.h, F.K j * F.D ^ j := ForestSpec.sum_fin_h_eq_Icc F.h (fun j => F.K j * F.D ^ j)

/-- Any independent set in `F₀` (possibly including leaves) dominates at most
    `∑_{j=1}^h K_j D^j` leaves. -/
theorem oldGraph_any_indep_cover_le (F : ForestSpec) (L : SlotLists F)
    (I : Finset (OldVert F L)) (hI : Indep (oldGraph F L) I) :
    ((oldLeaves F L).filter fun v => ∃ u ∈ I, (oldGraph F L).Adj u v).card ≤
      ∑ j ∈ Finset.Icc 1 F.h, F.K j * F.D ^ j := by
  classical
  let Ig : Finset (Guard F L) := Finset.univ.filter fun q => Sum.inr q ∈ I
  have hIg : ∀ q1 ∈ Ig, ∀ q2 ∈ Ig, ¬ (oldGraph F L).Adj (Sum.inr q1) (Sum.inr q2) := by
    intro q1 h1 q2 h2
    exact hI (Sum.inr q1) (Finset.mem_filter.mp h1).2 (Sum.inr q2) (Finset.mem_filter.mp h2).2
  have hcard_eq : ((oldLeaves F L).filter fun v => ∃ u ∈ I, (oldGraph F L).Adj u v).card ≤
      (Finset.univ.filter fun ℓ : Fin F.m => ∃ q ∈ Ig, q.coversLeaf ℓ).card := by
    refine Finset.card_le_card_of_injOn
      (fun v => match v with | Sum.inl ℓ => ℓ | Sum.inr _ => ⟨0, F.m_pos⟩) ?_ ?_
    · intro v hv
      obtain ⟨hvL, u, huI, huv⟩ := Finset.mem_filter.mp hv
      obtain ⟨ℓ, rfl⟩ := (mem_oldLeaves_iff F L v).mp hvL
      cases u with
      | inl _ => cases huv
      | inr q =>
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, huI⟩, huv⟩
    · intro a ha b hb hab
      obtain ⟨ℓ1, rfl⟩ := (mem_oldLeaves_iff F L a).mp (Finset.mem_filter.mp ha).1
      obtain ⟨ℓ2, rfl⟩ := (mem_oldLeaves_iff F L b).mp (Finset.mem_filter.mp hb).1
      exact congrArg Sum.inl hab
  exact hcard_eq.trans (oldGraph_guard_cover_le F L Ig hIg)

end JSP496
