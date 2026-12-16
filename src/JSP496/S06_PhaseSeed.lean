module

public import JSP496.S01_ForestParams
public import JSP496.S02_Hall
public import JSP496.S03_OldForest
public import JSP496.S04_ColorLift
public import JSP496.S05_Repair
public import JSP496.Probability
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section

/- S06: Probabilistic phase-seed tail bound and `S06_phase_seed` (`PHASE-SEED.md`).
   Also exports the unlifted `S06_old_tail` for `S07_index_graph`. -/

namespace JSP496

open scoped BigOperators
open Filter OAI.LeanBlast.SecondKahnKalai

attribute [local instance] Classical.propDecidable

noncomputable section

/-! ### Part 1: Reusable Bernoulli independence & pushforward lemmas -/

private lemma sum_bernoulliWeight {X : Type*} [Fintype X] [DecidableEq X]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ W : Finset X, bernoulliWeight p W = 1 :=
  (bernoulliLaw (X := X) p hp0 hp1).total

private lemma bernoulliWeight_map_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (e : X ≃ Y) (p : ℝ) (W : Finset X) :
    bernoulliWeight p (W.map e.toEmbedding) = bernoulliWeight p W := by
  rw [bernoulliWeight_eq_pow, bernoulliWeight_eq_pow, Finset.card_map, Fintype.card_congr e]

theorem bernoulliProbability_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (e : X ≃ Y) (p : ℝ) (E : Finset Y → Prop) :
    bernoulliProbability p E = bernoulliProbability p (fun W => E (W.map e.toEmbedding)) := by
  unfold bernoulliProbability
  symm
  refine Finset.sum_bij (fun W _ => W.map e.toEmbedding) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro W1 _ W2 _ h
    ext x
    simpa using Finset.ext_iff.mp h (e x)
  · intro U _
    refine ⟨U.map e.symm.toEmbedding, Finset.mem_univ _, ?_⟩
    ext y; simp
  · intro W _
    dsimp only
    rw [bernoulliWeight_map_equiv]

private lemma prod_le_pow_of_nonneg {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ) (c : ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ c) :
    ∏ i ∈ s, f i ≤ c ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have hale : f a ≤ c := hle a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hsle : ∏ i ∈ s, f i ≤ c ^ s.card :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => hle i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hale hsle hs0 (ha0.trans hale)

private lemma card_filter_compl_add {α : Type*} (s : Finset α) (p : α → Prop) :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext x; by_cases hx : p x <;> simp [hx]
  · rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

private lemma bernoulliExpectation_mul_of_disjoint {X : Type*} [Fintype X] [DecidableEq X]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset X) (f g : Finset X → ℝ)
    (hf : ∀ W, f W = f (W ∩ A)) (hg : ∀ W, g W = g (W \ A)) :
    bernoulliExpectation p (fun W => f W * g W) =
      bernoulliExpectation p f * bernoulliExpectation p g := by
  let P1 := {x : X // x ∈ A}
  let P2 := {x : X // x ∉ A}
  let join : Finset P1 × Finset P2 → Finset X := fun uv =>
    Finset.univ.filter fun x =>
      if hx : x ∈ A then (⟨x, hx⟩ : P1) ∈ uv.1 else (⟨x, hx⟩ : P2) ∈ uv.2
  have hwt_join : ∀ (U : Finset P1) (V : Finset P2),
      bernoulliWeight p (join (U, V)) = bernoulliWeight p U * bernoulliWeight p V := by
    intro U V
    unfold bernoulliWeight
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ A)]
    congr 1
    · symm
      refine Finset.prod_bij (fun (a : P1) _ => a.1) ?_ ?_ ?_ ?_
      · intro a _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩
      · intro a1 _ a2 _ h; exact Subtype.ext h
      · intro x hx; exact ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩
      · intro a _; simp [join, a.2]
    · symm
      refine Finset.prod_bij (fun (b : P2) _ => b.1) ?_ ?_ ?_ ?_
      · intro b _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩
      · intro b1 _ b2 _ h; exact Subtype.ext h
      · intro x hx; exact ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩
      · intro b _; simp [join, b.2]
  have hsplit : ∀ h : Finset X → ℝ,
      bernoulliExpectation p h =
        ∑ U : Finset P1, ∑ V : Finset P2,
          bernoulliWeight p U * bernoulliWeight p V * h (join (U, V)) := by
    intro h
    unfold bernoulliExpectation
    rw [← Fintype.sum_prod_type']
    symm
    refine Finset.sum_bij (fun uv _ => join uv) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · rintro ⟨U1, V1⟩ _ ⟨U2, V2⟩ _ heq
      apply Prod.ext
      · ext a; simpa [join, a.2] using Finset.ext_iff.mp heq a.1
      · ext b; simpa [join, b.2] using Finset.ext_iff.mp heq b.1
    · intro W _
      refine ⟨(Finset.univ.filter fun a : P1 => a.1 ∈ W,
               Finset.univ.filter fun b : P2 => b.1 ∈ W), Finset.mem_univ _, ?_⟩
      ext x; by_cases hx : x ∈ A <;> simp [join]
    · rintro ⟨U, V⟩ _; rw [hwt_join]
  let f' : Finset P1 → ℝ := fun U => f (join (U, ∅))
  let g' : Finset P2 → ℝ := fun V => g (join (∅, V))
  have hf_eq : ∀ U V, f (join (U, V)) = f' U := by
    intro U V
    dsimp only [f']
    rw [hf (join (U, V)), hf (join (U, ∅))]
    congr 1; ext x; by_cases hx : x ∈ A <;> simp [join, hx]
  have hg_eq : ∀ U V, g (join (U, V)) = g' V := by
    intro U V
    dsimp only [g']
    rw [hg (join (U, V)), hg (join (∅, V))]
    congr 1; ext x; by_cases hx : x ∈ A <;> simp [join, hx]
  rw [hsplit (fun W => f W * g W), hsplit f, hsplit g]
  simp_rw [hf_eq, hg_eq]
  have h1 : ∑ U : Finset P1, ∑ V : Finset P2, bernoulliWeight p U * bernoulliWeight p V * f' U =
      ∑ U : Finset P1, bernoulliWeight p U * f' U := by
    apply Finset.sum_congr rfl; intro U _
    have hstep : ∑ V : Finset P2, bernoulliWeight p U * bernoulliWeight p V * f' U =
        (bernoulliWeight p U * f' U) * ∑ V : Finset P2, bernoulliWeight p V := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun V _ => by ring
    rw [hstep, sum_bernoulliWeight (X := P2) hp0 hp1, mul_one]
  have h2 : ∑ U : Finset P1, ∑ V : Finset P2, bernoulliWeight p U * bernoulliWeight p V * g' V =
      ∑ V : Finset P2, bernoulliWeight p V * g' V := by
    have : ∀ U : Finset P1, ∑ V : Finset P2, bernoulliWeight p U * bernoulliWeight p V * g' V =
        bernoulliWeight p U * ∑ V : Finset P2, bernoulliWeight p V * g' V := by
      intro U; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro V _; ring
    simp_rw [this]
    rw [show (∑ U : Finset P1, bernoulliWeight p U * ∑ V : Finset P2, bernoulliWeight p V * g' V) =
        (∑ U : Finset P1, bernoulliWeight p U) * ∑ V : Finset P2, bernoulliWeight p V * g' V from
      (Finset.sum_mul _ _ _).symm, sum_bernoulliWeight (X := P1) hp0 hp1, one_mul]
  rw [h1, h2, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro U _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro V _
  ring

private theorem bernoulliProbability_forall_disjoint {X ι : Type*} [Fintype X] [DecidableEq X]
    [DecidableEq ι] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset ι) (B : ι → Finset X) (hdisj : (S : Set ι).PairwiseDisjoint B)
    (E : ι → Finset X → Prop)
    (hloc : ∀ i ∈ S, ∀ W, E i W ↔ E i (W ∩ B i)) :
    bernoulliProbability p (fun W => ∀ i ∈ S, E i W) =
      ∏ i ∈ S, bernoulliProbability p (E i) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.prod_empty]
    exact (bernoulliLaw (X := X) p hp0 hp1).prob_true
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hs_disj : (s : Set ι).PairwiseDisjoint B :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s))
    have hs_loc : ∀ i ∈ s, ∀ W, E i W ↔ E i (W ∩ B i) :=
      fun i hi => hloc i (Finset.mem_insert_of_mem hi)
    let f : Finset X → ℝ := fun W => if E a W then 1 else 0
    let g : Finset X → ℝ := fun W => if ∀ i ∈ s, E i W then 1 else 0
    have hf : ∀ W, f W = f (W ∩ B a) := by
      intro W; simp only [f, ← hloc a (Finset.mem_insert_self a s) W]
    have hg : ∀ W, g W = g (W \ B a) := by
      intro W; simp only [g]
      have hiff : (∀ i ∈ s, E i W) ↔ (∀ i ∈ s, E i (W \ B a)) := by
        apply forall₂_congr; intro i hi
        rw [hs_loc i hi W, hs_loc i hi (W \ B a)]
        have hda : Disjoint (B i) (B a) :=
          hdisj (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self a s) (fun h => ha (h ▸ hi))
        have heq : (W \ B a) ∩ B i = W ∩ B i := by
          ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Finset.disjoint_left.mp hda h.2⟩, h.2⟩⟩
        rw [heq]
      simp [hiff]
    rw [bernoulliProbability_eq_expectation (P := fun W => ∀ i ∈ insert a s, E i W),
      bernoulliProbability_eq_expectation (P := E a), ← ih hs_disj hs_loc,
      bernoulliProbability_eq_expectation (P := fun W => ∀ i ∈ s, E i W)]
    have hconv : bernoulliExpectation p (fun W => if ∀ i ∈ insert a s, E i W then (1 : ℝ) else 0) =
        bernoulliExpectation p (fun W => f W * g W) := by
      unfold bernoulliExpectation
      apply Finset.sum_congr rfl; intro W _; congr 1
      simp only [f, g, Finset.mem_insert, forall_eq_or_imp]
      by_cases h1 : E a W <;> by_cases h2 : ∀ i ∈ s, E i W <;> simp [h1, h2]
    have hmul' := bernoulliExpectation_mul_of_disjoint hp0 hp1 (B a) f g hf hg
    have hrf : bernoulliExpectation p f = bernoulliExpectation p (fun W => if E a W then 1 else 0) := rfl
    have hrg : bernoulliExpectation p g = bernoulliExpectation p (fun W => if ∀ i ∈ s, E i W then 1 else 0) := rfl
    convert hconv.trans (hmul'.trans (by rw [hrf, hrg]))

theorem bernoulliProbability_prod_fst_exists {V C : Type*} [Fintype V] [Fintype C]
    [DecidableEq V] [DecidableEq C] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E : Finset V → Prop) :
    bernoulliProbability (X := V × C) p
        (fun W => E (Finset.univ.filter fun v => ∃ c : C, (v, c) ∈ W)) =
      bernoulliProbability (X := V) (1 - (1 - p) ^ Fintype.card C) E := by
  let supp : (V → Finset C) → Finset V := fun φ => Finset.univ.filter fun v => (φ v).Nonempty
  let toSet : (V → Finset C) → Finset (V × C) := fun φ => Finset.univ.filter fun x => x.2 ∈ φ x.1
  have hwt : ∀ φ : V → Finset C,
      bernoulliWeight p (toSet φ) = ∏ v : V, bernoulliWeight p (φ v) := by
    intro φ
    unfold bernoulliWeight
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl; intro v _
    apply Finset.prod_congr rfl; intro c _
    simp [toSet]
  have hsupp_eq : ∀ φ : V → Finset C,
      (Finset.univ.filter fun v => ∃ c : C, (v, c) ∈ toSet φ) = supp φ := by
    intro φ; ext v
    simp only [supp, toSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hlhs : bernoulliProbability (X := V × C) p
        (fun W => E (Finset.univ.filter fun v => ∃ c : C, (v, c) ∈ W)) =
      ∑ φ : V → Finset C, if E (supp φ) then ∏ v : V, bernoulliWeight p (φ v) else 0 := by
    unfold bernoulliProbability
    symm
    refine Finset.sum_bij (fun φ _ => toSet φ) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro φ1 _ φ2 _ h
      funext v; ext c
      simpa [toSet] using Finset.ext_iff.mp h (v, c)
    · intro W _
      refine ⟨fun v => Finset.univ.filter fun c => (v, c) ∈ W, Finset.mem_univ _, ?_⟩
      ext ⟨v, c⟩; simp [toSet]
    · intro φ _
      dsimp only
      simp only [hsupp_eq, hwt]
  have hfiber : ∀ D : Finset V,
      (∑ φ : V → Finset C, if supp φ = D then ∏ v : V, bernoulliWeight p (φ v) else 0) =
        bernoulliWeight (1 - (1 - p) ^ Fintype.card C) D := by
    intro D
    have hterm : ∀ φ : V → Finset C,
        (if supp φ = D then ∏ v : V, bernoulliWeight p (φ v) else 0) =
          ∏ v : V, if ((φ v).Nonempty ↔ v ∈ D) then bernoulliWeight p (φ v) else 0 := by
      intro φ
      by_cases h : supp φ = D
      · rw [ite_eq_left h]
        apply Finset.prod_congr rfl; intro v _
        have hv : (φ v).Nonempty ↔ v ∈ D := by rw [← h]; simp [supp]
        rw [ite_eq_left hv]
      · rw [ite_eq_right h]
        have hex : ∃ v : V, ¬ ((φ v).Nonempty ↔ v ∈ D) := by
          by_contra hall; push Not at hall
          exact h (by ext v; simpa [supp] using hall v)
        obtain ⟨v0, hv0⟩ := hex
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ v0) (ite_eq_right hv0)
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (v : V) (S : Finset C) =>
      if (S.Nonempty ↔ v ∈ D) then bernoulliWeight p S else 0)]
    show _ = ∏ v : V, if v ∈ D then (1 - (1 - p) ^ Fintype.card C) else 1 - (1 - (1 - p) ^ Fintype.card C)
    apply Finset.prod_congr rfl; intro v _
    have hempty : bernoulliWeight p (∅ : Finset C) = (1 - p) ^ Fintype.card C := by
      rw [bernoulliWeight_eq_pow]; simp
    have htot : ∑ S : Finset C, bernoulliWeight p S = 1 := sum_bernoulliWeight hp0 hp1
    by_cases hv : v ∈ D
    · rw [ite_eq_left hv]
      have h1 : ∀ S : Finset C,
          (if (S.Nonempty ↔ v ∈ D) then bernoulliWeight p S else 0) =
            bernoulliWeight p S - (if S = ∅ then bernoulliWeight p S else 0) := by
        intro S
        by_cases hS : S = ∅
        · simp [hS, hv]
        · simp [hS, hv, Finset.nonempty_iff_ne_empty.mpr hS]
      rw [Finset.sum_congr rfl fun S _ => h1 S, Finset.sum_sub_distrib, htot,
        Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), hempty]
    · rw [ite_eq_right hv]
      have h1 : ∀ S : Finset C,
          (if (S.Nonempty ↔ v ∈ D) then bernoulliWeight p S else 0) =
            if S = ∅ then bernoulliWeight p S else 0 := by
        intro S
        by_cases hS : S = ∅
        · simp [hS, hv]
        · simp [hS, hv, Finset.nonempty_iff_ne_empty.mpr hS]
      rw [Finset.sum_congr rfl fun S _ => h1 S, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ _), hempty]
      ring
  rw [hlhs]
  have hgroup : ∀ φ : V → Finset C,
      (if E (supp φ) then ∏ v : V, bernoulliWeight p (φ v) else 0) =
        ∑ D : Finset V, if E D then (if supp φ = D then ∏ v : V, bernoulliWeight p (φ v) else 0) else 0 := by
    intro φ
    rw [Finset.sum_eq_single (supp φ)]
    · simp
    · intro D _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hgroup]
  rw [Finset.sum_comm]
  unfold bernoulliProbability
  apply Finset.sum_congr rfl; intro D _
  by_cases hED : E D <;> simp [hED, hfiber D]

/-! ### Part 2: Main Bernoulli tail bound on the unlifted forest graph `F₀` -/

/-- The physical vertex fiber in `OldVert F L` controlling availability of tree node `u`. -/
def nodeBlock (F : ForestSpec) (L : SlotLists F) (u : TreeNode F) : Finset (OldVert F L) :=
  if h0 : u.1.val = 0 then
    {Sum.inl ⟨u.2.val, by simpa [h0, ForestSpec.r_zero] using u.2.isLt⟩}
  else
    Finset.univ.filter fun v => ∃ g : Guard F L, v = Sum.inr g ∧ g.treeNode = u

private lemma nodeBlock_disjoint (F : ForestSpec) (L : SlotLists F)
    {u1 u2 : TreeNode F} (hne : u1 ≠ u2) :
    Disjoint (nodeBlock F L u1) (nodeBlock F L u2) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  unfold nodeBlock at h1 h2
  by_cases z1 : u1.1.val = 0 <;> by_cases z2 : u2.1.val = 0
  · simp only [z1, z2, dite_true, Finset.mem_singleton] at h1 h2
    have hval := congrArg Fin.val (Sum.inl.inj (h1.symm.trans h2))
    dsimp at hval
    rcases u1 with ⟨⟨i1, hi1⟩, x1⟩; rcases u2 with ⟨⟨i2, hi2⟩, x2⟩
    dsimp at z1 z2 hval; subst z1; subst z2
    exact hne (Sigma.ext rfl (heq_of_eq (Fin.ext hval)))
  · simp only [z1, z2, dite_true, dite_false, Finset.mem_singleton, Finset.mem_filter] at h1 h2
    obtain ⟨_, g, hg, _⟩ := h2
    exact Sum.inl_ne_inr (h1.symm.trans hg)
  · simp only [z1, z2, dite_true, dite_false, Finset.mem_singleton, Finset.mem_filter] at h1 h2
    obtain ⟨_, g, hg, _⟩ := h1
    exact Sum.inl_ne_inr (h2.symm.trans hg)
  · simp only [z1, z2, dite_false, Finset.mem_filter] at h1 h2
    obtain ⟨_, g1, hg1, ht1⟩ := h1
    obtain ⟨_, g2, hg2, ht2⟩ := h2
    have : g1 = g2 := Sum.inr.inj (hg1.symm.trans hg2)
    exact hne (ht1.symm.trans (this ▸ ht2))

private lemma nodeAvail_local (F : ForestSpec) (L : SlotLists F)
    (u : TreeNode F) (D : Finset (OldVert F L)) :
    nodeAvail F L D u ↔ nodeAvail F L (D ∩ nodeBlock F L u) u := by
  rcases u with ⟨⟨k, hk⟩, x⟩
  cases k with
  | zero =>
    let ℓ : Fin F.m := ⟨x.val, x.isLt⟩
    have hueq : (⟨⟨0, hk⟩, x⟩ : TreeNode F) = leafNode F ℓ := rfl
    rw [hueq, nodeAvail_leaf, nodeAvail_leaf]
    simp [nodeBlock, leafNode]
  | succ k' =>
    let j : Fin F.h := ⟨k', by omega⟩
    let x' : Fin (F.r (j.val + 1)) := ⟨x.val, x.isLt⟩
    have hueq : (⟨⟨k' + 1, hk⟩, x⟩ : TreeNode F) = internalNode F j x' := rfl
    rw [hueq, nodeAvail_internal, nodeAvail_internal]
    have hsurv : survivingSlots F L (D ∩ nodeBlock F L (internalNode F j x')) j x' =
        survivingSlots F L D j x' := by
      ext s
      simp only [survivingSlots, Finset.mem_filter, Finset.mem_inter]
      apply and_congr_right; intro _
      apply exists_congr; intro hs'
      apply exists_congr; intro c
      have hmem : (Sum.inr ⟨j, x', s, hs', c⟩ : OldVert F L) ∈ nodeBlock F L (internalNode F j x') := by
        unfold nodeBlock
        rw [dite_eq_right (by dsimp [internalNode]; omega)]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, rfl, rfl⟩
      simp [hmem]
    rw [hsurv]

private lemma node_unavail_prob (F : ForestSpec) (L : SlotLists F)
    (hL : ∀ j x, (L j x).card = 16) (_hw0 : F.w 0 = 1)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (u : TreeNode F) :
    bernoulliProbability (X := OldVert F L) q (fun D => ¬ nodeAvail F L D u) ≤
      (if u.1.val = 0 then q else (2 : ℝ) ^ 16 * q ^ (8 * F.w u.1.val)) := by
  let μ := bernoulliLaw (X := OldVert F L) q hq0 hq1
  rcases u with ⟨⟨k, hk⟩, x⟩
  cases k with
  | zero =>
    dsimp only
    rw [ite_eq_left rfl]
    let ℓ : Fin F.m := ⟨x.val, x.isLt⟩
    have hueq : (⟨⟨0, hk⟩, x⟩ : TreeNode F) = leafNode F ℓ := rfl
    rw [hueq]
    have hiff : ∀ D : Finset (OldVert F L),
        ¬ nodeAvail F L D (leafNode F ℓ) ↔ ({Sum.inl ℓ} : Finset (OldVert F L)) ⊆ D := by
      intro D; simp [nodeAvail_leaf]
    have heq : bernoulliProbability q (fun D => ¬ nodeAvail F L D (leafNode F ℓ)) =
        bernoulliProbability q (fun D => ({Sum.inl ℓ} : Finset (OldVert F L)) ⊆ D) :=
      Finset.sum_congr rfl fun D _ => by simp [hiff D]
    rw [heq, bernoulliProbability_subset q {Sum.inl ℓ}]
    simp
  | succ k' =>
    dsimp only
    rw [ite_eq_right (by omega : ¬ k' + 1 = 0)]
    let j : Fin F.h := ⟨k', by omega⟩
    let x' : Fin (F.r (j.val + 1)) := ⟨x.val, x.isLt⟩
    have hueq : (⟨⟨k' + 1, hk⟩, x⟩ : TreeNode F) = internalNode F j x' := rfl
    rw [hueq]
    let dead : Fin (F.K (j.val + 1)) → Finset (OldVert F L) → Prop := fun s D =>
      ∀ (hs : s ∈ L j x') (c : Fin (F.w (j.val + 1))), Sum.inr ⟨j, x', s, hs, c⟩ ∈ D
    have himp : ∀ D, ¬ nodeAvail F L D (internalNode F j x') →
        8 ≤ ((L j x').filter fun s => dead s D).card := by
      intro D hna
      rw [nodeAvail_internal] at hna
      have hpart : (survivingSlots F L D j x').card + ((L j x').filter fun s => dead s D).card = 16 := by
        rw [← hL j x', ← Finset.card_union_of_disjoint]
        · congr 1; ext s
          simp only [Finset.mem_union, survivingSlots, Finset.mem_filter, dead]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hs
            by_cases hc : ∃ c : Fin (F.w (j.val + 1)), Sum.inr ⟨j, x', s, hs, c⟩ ∉ D
            · exact Or.inl ⟨hs, hs, hc⟩
            · push Not at hc; exact Or.inr ⟨hs, fun _ c => hc c⟩
        · rw [Finset.disjoint_left]; intro s h1 h2
          obtain ⟨hs, c, hc⟩ := (Finset.mem_filter.mp h1).2
          exact hc ((Finset.mem_filter.mp h2).2 hs c)
      omega
    have hcorr : ∀ T ∈ (L j x').powersetCard 8,
        μ.prob (fun D => ∀ s ∈ T, dead s D) ≤ q ^ (8 * F.w (k' + 1)) := by
      intro T hT
      obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
      let mkG : {s : Fin (F.K (j.val + 1)) // s ∈ T} × Fin (F.w (j.val + 1)) → OldVert F L :=
        fun p => Sum.inr ⟨j, x', p.1.1, hTsub p.1.2, p.2⟩
      have hmkG_inj : Function.Injective mkG := by
        rintro ⟨⟨s1, _⟩, c1⟩ ⟨⟨s2, _⟩, c2⟩ heq
        simp only [mkG, Sum.inr.injEq, Guard.mk.injEq] at heq
        obtain ⟨_, _, hs, hc⟩ := heq
        exact Prod.ext (Subtype.ext (eq_of_heq hs)) (eq_of_heq hc)
      let GT : Finset (OldVert F L) := (T.attach ×ˢ Finset.univ).image mkG
      have hGT_card : GT.card = 8 * F.w (k' + 1) := by
        rw [Finset.card_image_of_injective _ hmkG_inj, Finset.card_product,
          Finset.card_attach, hTcard, Finset.card_univ, Fintype.card_fin]
      have hsub : ∀ D, (∀ s ∈ T, dead s D) → GT ⊆ D := by
        intro D hD v hv
        obtain ⟨⟨⟨s, hsT⟩, c⟩, _, rfl⟩ := Finset.mem_image.mp hv
        exact hD s hsT (hTsub hsT) c
      calc μ.prob (fun D => ∀ s ∈ T, dead s D)
          ≤ μ.prob (fun D => GT ⊆ D) := μ.prob_mono hsub
        _ = q ^ GT.card := bernoulliProbability_subset q GT
        _ = q ^ (8 * F.w (k' + 1)) := by rw [hGT_card]
    have hbound := finiteLaw_card_filter_ge_le μ (L j x') dead 8 (q ^ (8 * F.w (k' + 1))) hcorr
    calc bernoulliProbability q (fun D => ¬ nodeAvail F L D (internalNode F j x'))
        ≤ (Nat.choose (L j x').card 8 : ℝ) * q ^ (8 * F.w (k' + 1)) :=
          (μ.prob_mono fun D hD => by convert himp D hD).trans hbound
      _ ≤ (2 : ℝ) ^ 16 * q ^ (8 * F.w (k' + 1)) := by
          rw [hL j x']
          exact mul_le_mul_of_nonneg_right (choose_le_two_pow 16 8) (pow_nonneg hq0 _)

private lemma level_fail_prob {b : ℕ} {z : ℝ} (P : ForestParams b z)
    (L : SlotLists (ForestSpec.ofParams P))
    (hL : ∀ j x, (L j x).card = 16)
    {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / (b : ℝ) ^ 39) (hq1 : q ≤ 1)
    (j : Fin (ForestSpec.ofParams P).h) :
    bernoulliProbability (X := OldVert (ForestSpec.ofParams P) L) q
        (fun D => ¬ (Finset.univ.filter fun x : Fin ((ForestSpec.ofParams P).r j.val) =>
          ¬ nodeAvail (ForestSpec.ofParams P) L D ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, x⟩).card ≤
            P.cap (j.val + 1)) ≤
      Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 15 * (((P.h + 2 : ℕ) : ℝ) ^ 7))) := by
  let F := ForestSpec.ofParams P
  have hb' := P.hb
  let μ := bernoulliLaw (X := OldVert F L) q hq0 hq1
  set t : ℕ := P.cap (j.val + 1) + 1
  have ht1 : 1 ≤ t := Nat.succ_pos _
  let E : Fin (F.r j.val) → Finset (OldVert F L) → Prop :=
    fun x D => ¬ nodeAvail F L D ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, x⟩
  have hnode1 : ∀ x : Fin (F.r j.val),
      bernoulliProbability q (E x) ≤ (1 / (b : ℝ) ^ 39) ^ (P.w j.val) := by
    intro x
    have h0 := node_unavail_prob F L hL rfl hq0 hq1 ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, x⟩
    by_cases hj0 : j.val = 0
    · dsimp only at h0; rw [ite_eq_left hj0] at h0
      rw [hj0]; simpa [ForestParams.w, forestW] using h0.trans hq
    · dsimp only at h0; rw [ite_eq_right hj0] at h0
      refine h0.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq _) (by positivity)).trans ?_)
      exact P.node_unavail_base
  have hcorr : ∀ T ∈ (Finset.univ : Finset (Fin (F.r j.val))).powersetCard t,
      μ.prob (fun D => ∀ x ∈ T, E x D) ≤ ((1 / (b : ℝ) ^ 39) ^ (P.w j.val)) ^ t := by
    intro T hT
    have hTcard : T.card = t := (Finset.mem_powersetCard.mp hT).2
    let B : Fin (F.r j.val) → Finset (OldVert F L) :=
      fun x => nodeBlock F L ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, x⟩
    have hdisj : (T : Set (Fin (F.r j.val))).PairwiseDisjoint B := by
      intro x1 _ x2 _ hne
      exact nodeBlock_disjoint F L fun h => hne (eq_of_heq (Sigma.ext_iff.mp h).2)
    have hloc : ∀ x ∈ T, ∀ D, E x D ↔ E x (D ∩ B x) := fun x _ D =>
      not_congr (nodeAvail_local F L _ D)
    rw [show μ.prob (fun D => ∀ x ∈ T, E x D) = ∏ x ∈ T, bernoulliProbability q (E x) from
      bernoulliProbability_forall_disjoint hq0 hq1 T B hdisj E hloc]
    rw [← hTcard]
    exact prod_le_pow_of_nonneg T _ _ (fun x _ => μ.prob_nonneg (E x)) (fun x _ => hnode1 x)
  have hcard_bd := finiteLaw_card_filter_ge_le μ Finset.univ E t _ hcorr
  have hstep1 : μ.prob (fun D => ¬ (Finset.univ.filter fun x => E x D).card ≤ P.cap (j.val + 1)) ≤
      (Nat.choose (P.r j.val) t : ℝ) * ((1 / (b : ℝ) ^ 39) ^ (P.w j.val)) ^ t := by
    have hcard_eq : (Finset.univ : Finset (Fin (F.r j.val))).card = P.r j.val := Fintype.card_fin _
    rw [hcard_eq] at hcard_bd
    refine (μ.prob_mono fun D hD => ?_).trans hcard_bd
    have hge : t ≤ (Finset.univ.filter fun x => E x D).card := by omega
    convert hge
  have ha_pos : 0 < P.aReal (j.val + 1) := by
    unfold ForestParams.aReal
    have : (0 : ℝ) < (P.r (j.val + 1) : ℝ) := by exact_mod_cast P.r_pos _
    positivity
  have ha_lt_t : P.aReal (j.val + 1) < (t : ℝ) := P.aReal_lt_cap_succ (j.val + 1)
  have hbase : Real.exp 1 * (P.r j.val : ℝ) / (t : ℝ) * (1 / (b : ℝ) ^ 39) ^ (P.w j.val) ≤
      Real.exp (-(P.w j.val : ℝ)) := by
    have hdiv : Real.exp 1 * (P.r j.val : ℝ) / (t : ℝ) ≤
        Real.exp 1 * (P.r j.val : ℝ) / P.aReal (j.val + 1) :=
      div_le_div_of_nonneg_left (by positivity) ha_pos ha_lt_t.le
    have hreq : Real.exp 1 * (P.r j.val : ℝ) / P.aReal (j.val + 1) =
        Real.exp 1 * (b : ℝ) ^ 9 * (((j.val + 2 : ℕ) : ℝ) ^ 5) := by
      rw [P.aReal_succ_eq j.isLt]
      have hrpos : (P.r j.val : ℝ) ≠ 0 := (Nat.cast_pos.mpr (P.r_pos j.val)).ne'
      field_simp
    rw [hreq] at hdiv
    exact (mul_le_mul_of_nonneg_right hdiv (by positivity)).trans (P.level_tail_base j.val)
  calc μ.prob (fun D => ¬ (Finset.univ.filter fun x => E x D).card ≤ P.cap (j.val + 1))
      ≤ (Real.exp 1 * (P.r j.val : ℝ) / (t : ℝ)) ^ t * ((1 / (b : ℝ) ^ 39) ^ (P.w j.val)) ^ t :=
        hstep1.trans (mul_le_mul_of_nonneg_right (choose_le_exp_pow (P.r j.val) t ht1) (by positivity))
    _ = (Real.exp 1 * (P.r j.val : ℝ) / (t : ℝ) * (1 / (b : ℝ) ^ 39) ^ (P.w j.val)) ^ t :=
        (mul_pow _ _ t).symm
    _ ≤ (Real.exp (-(P.w j.val : ℝ))) ^ t := pow_le_pow_left₀ (by positivity) hbase t
    _ = Real.exp (-((t : ℝ) * (P.w j.val : ℝ))) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-(P.aReal (j.val + 1) * (P.w j.val : ℝ))) := by
        apply Real.exp_le_exp.mpr
        have : 0 ≤ (P.w j.val : ℝ) := Nat.cast_nonneg _
        nlinarith
    _ ≤ Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 15 * (((P.h + 2 : ℕ) : ℝ) ^ 7))) := by
        apply Real.exp_le_exp.mpr; rw [neg_div]; linarith [P.aReal_succ_mul_w_ge j.isLt]

/-- Unlifted Bernoulli failure probability bound for any `0 ≤ q ≤ 1 / b^39`. -/
theorem S06_old_tail {b : ℕ} {z : ℝ} (P : ForestParams b z)
    (L : SlotLists (ForestSpec.ofParams P))
    (hL : ∀ j x, (L j x).card = 16)
    {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / (b : ℝ) ^ 39) :
    bernoulliProbability (X := OldVert (ForestSpec.ofParams P) L) q
        (fun D => ¬ Repairable (ForestSpec.ofParams P) L P.cap D) ≤
      Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 30 * ((P.h : ℝ) + 2) ^ 12)) := by
  let F := ForestSpec.ofParams P
  have hb' := P.hb
  have hinv_le1 : 1 / (b : ℝ) ^ 39 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ b by omega))
  have hq1 : q ≤ 1 := hq.trans hinv_le1
  let μ := bernoulliLaw (X := OldVert F L) q hq0 hq1
  have hroot : μ.prob (fun D => ¬ ∀ u : TreeNode F, u.1.val = F.h → nodeAvail F L D u) ≤
      (P.R : ℝ) * Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 22 * (((P.h + 2 : ℕ) : ℝ) ^ 8))) := by
    have himp : ∀ D, (¬ ∀ u : TreeNode F, u.1.val = F.h → nodeAvail F L D u) →
        ∃ x : Fin (F.r F.h), ¬ nodeAvail F L D ⟨⟨F.h, Nat.lt_succ_self _⟩, x⟩ := by
      intro D hD; push Not at hD
      obtain ⟨⟨⟨k, hk⟩, x⟩, hkh, hna⟩ := hD
      dsimp at hkh; subst hkh; exact ⟨x, hna⟩
    have h1 := P.h_ge_ten
    calc μ.prob (fun D => ¬ ∀ u : TreeNode F, u.1.val = F.h → nodeAvail F L D u)
        ≤ μ.prob (fun D => ∃ x : Fin (F.r F.h), ¬ nodeAvail F L D ⟨⟨F.h, Nat.lt_succ_self _⟩, x⟩) :=
          μ.prob_mono himp
      _ ≤ ∑ x : Fin (F.r F.h), μ.prob (fun D => ¬ nodeAvail F L D ⟨⟨F.h, Nat.lt_succ_self _⟩, x⟩) :=
          finiteLaw_prob_exists_le μ _
      _ ≤ ∑ _x : Fin (F.r F.h),
            Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 22 * (((P.h + 2 : ℕ) : ℝ) ^ 8))) := by
          apply Finset.sum_le_sum; intro x _
          have hn := node_unavail_prob F L hL rfl hq0 hq1 ⟨⟨F.h, Nat.lt_succ_self _⟩, x⟩
          dsimp only at hn; rw [ite_eq_right (show F.h ≠ 0 by dsimp [F]; omega)] at hn
          calc bernoulliProbability q (fun D => ¬ nodeAvail F L D ⟨⟨F.h, Nat.lt_succ_self _⟩, x⟩)
              ≤ (2 : ℝ) ^ 16 * (1 / (b : ℝ) ^ 39) ^ (8 * P.w P.h) :=
                hn.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq _) (by positivity))
            _ ≤ (1 / (b : ℝ) ^ 39) ^ (P.w P.h) := P.node_unavail_base
            _ ≤ Real.exp (-(P.w P.h : ℝ)) := P.inv_b39_pow_le_exp_neg (P.w P.h)
            _ ≤ Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 22 * (((P.h + 2 : ℕ) : ℝ) ^ 8))) := by
                apply Real.exp_le_exp.mpr; rw [neg_div]; linarith [P.w_top_ge]
      _ = (P.R : ℝ) * Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 22 * (((P.h + 2 : ℕ) : ℝ) ^ 8))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ForestSpec.r_top]; rfl
  let lvlBad : Fin F.h → Finset (OldVert F L) → Prop := fun j D =>
    ¬ (Finset.univ.filter fun x : Fin (F.r j.val) =>
      ¬ nodeAvail F L D ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, x⟩).card ≤ P.cap (j.val + 1)
  have hlevels_all : μ.prob (fun D => ∃ j : Fin F.h, lvlBad j D) ≤
      (P.h : ℝ) * Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 15 * (((P.h + 2 : ℕ) : ℝ) ^ 7))) := by
    calc μ.prob (fun D => ∃ j : Fin F.h, lvlBad j D)
        ≤ ∑ j : Fin F.h, μ.prob (lvlBad j) := finiteLaw_prob_exists_le μ lvlBad
      _ ≤ ∑ _j : Fin F.h, Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 15 * (((P.h + 2 : ℕ) : ℝ) ^ 7))) :=
          Finset.sum_le_sum fun j _ => level_fail_prob P L hL hq0 hq hq1 j
      _ = (P.h : ℝ) * Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 15 * (((P.h + 2 : ℕ) : ℝ) ^ 7))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl
  have hnot_rep : ∀ D, ¬ Repairable F L P.cap D →
      (∃ j : Fin F.h, lvlBad j D) ∨ (¬ ∀ u : TreeNode F, u.1.val = F.h → nodeAvail F L D u) := by
    intro D hD; unfold Repairable at hD
    by_cases hr : ∀ u : TreeNode F, u.1.val = F.h → nodeAvail F L D u
    · left; push Not at hD; obtain ⟨j, hj⟩ := hD hr; exact ⟨j, by dsimp [lvlBad]; omega⟩
    · exact Or.inr hr
  calc bernoulliProbability q (fun D => ¬ Repairable F L P.cap D)
      ≤ μ.prob (fun D => (∃ j : Fin F.h, lvlBad j D) ∨
          (¬ ∀ u : TreeNode F, u.1.val = F.h → nodeAvail F L D u)) := μ.prob_mono hnot_rep
    _ ≤ μ.prob (fun D => ∃ j : Fin F.h, lvlBad j D) +
          μ.prob (fun D => ¬ ∀ u : TreeNode F, u.1.val = F.h → nodeAvail F L D u) :=
        μ.prob_union_le _ _
    _ ≤ (P.h : ℝ) * Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 15 * (((P.h + 2 : ℕ) : ℝ) ^ 7))) +
          (P.R : ℝ) * Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 22 * (((P.h + 2 : ℕ) : ℝ) ^ 8))) :=
        add_le_add hlevels_all hroot
    _ ≤ Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 30 * (((P.h + 2 : ℕ) : ℝ) ^ 12))) := P.tail_sum_le
    _ = Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 30 * ((P.h : ℝ) + 2) ^ 12)) := by push_cast; rfl

/-- Helper assembling a `RobustHall` slot assignment for any `ForestParams`. -/
theorem S06_exists_slotLists {b : ℕ} {z : ℝ} (P : ForestParams b z) :
    ∃ L : SlotLists (ForestSpec.ofParams P),
      ∀ j : Fin P.h, RobustHall (P.r (j.val + 1)) (P.K (j.val + 1)) (P.cap (j.val + 1)) (L j) := by
  have hex : ∀ j : Fin P.h, ∃ Lj,
      RobustHall (P.r (j.val + 1)) (P.K (j.val + 1)) (P.cap (j.val + 1)) Lj := fun j =>
    S02_hall_exists (P.r (j.val + 1)) (P.K (j.val + 1)) (P.cap (j.val + 1))
      (P.K_ge_16 j.isLt) (P.cap_lt_K j.isLt) (P.hall_small j.isLt)
  exact ⟨fun j => (hex j).choose, fun j => (hex j).choose_spec⟩

/-! ### Part 3: Main S06 contract (`S06_phase_seed`) -/

theorem S06_phase_seed :
    ∀ᶠ b : ℕ in atTop, ∀ z : ℝ, (b : ℝ)^100 ≤ z →
      ∃ (m h g n : ℕ) (F : LeafGuard b n),
        (1 - 1/(b : ℝ)^10)*z ≤ (m : ℝ) ∧ (m : ℝ) ≤ z ∧
        10 ≤ h ∧ (h : ℝ) ≤ Real.log m ∧
        16*(m : ℝ)/(b : ℝ)^6 ≤ (g : ℝ) ∧
        (g : ℝ) ≤ 64*(m : ℝ)/(b : ℝ)^6 ∧
        F.leaves.card = b*m ∧
        (∀ j, (F.leafColor j).card = m ∧ (F.guardColor j).card = g) ∧
        F.Valid ∧ F.CoverBound (2*(m : ℝ)) ∧
        hitWeight F.graph (1/(b : ℝ)^40) ≤
          Real.exp (-(m : ℝ)/((b : ℝ)^30 * ((h : ℝ)+2)^12)) := by
  rw [Filter.eventually_atTop]
  refine ⟨1000, fun b hb z hz => ?_⟩
  let P := buildForestParams b z hb hz
  let FS := ForestSpec.ofParams P
  obtain ⟨L, hhall⟩ := S06_exists_slotLists P
  have hL16 : ∀ j x, (L j x).card = 16 := fun j => (hhall j).1
  refine ⟨P.m, P.h, P.g, liftCard FS L b, liftLeafGuard FS L b,
    P.m_ge, P.m_le_z, P.h_ge_ten, P.h_le_log_m, P.g_ge, P.g_le,
    liftLeafGuard_leaves_card FS L b,
    fun j => ⟨liftLeafGuard_leafColor_card FS L b j, liftLeafGuard_guardColor_card FS L b hL16 j⟩,
    liftLeafGuard_valid FS L b,
    liftLeafGuard_coverBound FS L b P.sum_K_mul_D_pow_le_nat, ?_⟩
  set p : ℝ := 1 / (b : ℝ) ^ 40
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    simp only [p]; rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ b by omega))
  set q : ℝ := 1 - (1 - p) ^ b
  have hq0 : 0 ≤ q := by
    simp only [q]
    linarith [pow_le_one₀ (by linarith : 0 ≤ 1 - p) (by linarith : 1 - p ≤ 1) (n := b)]
  have hq_le : q ≤ 1 / (b : ℝ) ^ 39 := by
    have hbern : 1 - (b : ℝ) * p ≤ (1 - p) ^ b := by
      have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -p) b
      rwa [show (1 : ℝ) + -p = 1 - p by ring, show (1 : ℝ) + (b : ℝ) * -p = 1 - (b : ℝ) * p by ring] at h
    have hbp : (b : ℝ) * p = 1 / (b : ℝ) ^ 39 := by simp only [p]; field_simp
    simp only [q]; linarith
  rw [hitWeight_eq_bernoulliProbability, bernoulliProbability_equiv (liftEquiv FS L b)]
  have himp1 : ∀ W : Finset (LiftVert FS L b),
      Hits (liftLeafGuard FS L b).graph (W.map (liftEquiv FS L b).toEmbedding) →
        ¬ Repairable FS L P.cap (damagedOfLift W) := by
    intro W hW
    have hW' : Hits (liftGraph FS L b) W := by
      have h := (hits_liftLeafGuard_iff FS L b (W.map (liftEquiv FS L b).toEmbedding)).mp hW
      have heq : (W.map (liftEquiv FS L b).toEmbedding).map (liftEquiv FS L b).symm.toEmbedding = W := by
        ext x; simp
      rwa [heq] at h
    exact fun hrep => S05_not_hits_of_repairable FS L P.cap (damagedOfLift W) hhall hrep
      (hits_damaged_of_hits_lift FS L b (by omega) W hW')
  have hpush : bernoulliProbability (X := LiftVert FS L b) p
        (fun W => ¬ Repairable FS L P.cap (damagedOfLift W)) =
      bernoulliProbability (X := OldVert FS L) q (fun D => ¬ Repairable FS L P.cap D) := by
    have h := bernoulliProbability_prod_fst_exists (V := OldVert FS L) (C := Fin b) hp0 hp1
      (fun D => ¬ Repairable FS L P.cap D)
    rw [Fintype.card_fin] at h
    refine (Finset.sum_congr rfl fun W _ => ?_).trans (h.trans (Finset.sum_congr rfl fun D _ => ?_))
    · have hdeq : damagedOfLift W = Finset.univ.filter fun v => ∃ c : Fin b, (v, c) ∈ W := by
        ext v; simp [damagedOfLift]
      dsimp only
      simp only [hdeq]
      convert rfl
    · convert rfl
  calc bernoulliProbability p
        (fun W => Hits (liftLeafGuard FS L b).graph (W.map (liftEquiv FS L b).toEmbedding))
      ≤ bernoulliProbability p (fun W => ¬ Repairable FS L P.cap (damagedOfLift W)) :=
        (bernoulliLaw p hp0 hp1).prob_mono himp1
    _ = bernoulliProbability (X := OldVert FS L) q (fun D => ¬ Repairable FS L P.cap D) := hpush
    _ ≤ Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 30 * ((P.h : ℝ) + 2) ^ 12)) :=
        S06_old_tail P L hL16 hq0 hq_le

end

end JSP496
