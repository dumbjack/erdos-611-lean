module

public import JSP496.G04_LeafCoverage
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/- P03: Exact permutation-pullback vs. Bernoulli comparison for monotone events
   (`P_fixed(E) ≤ 2 * P_Bernoulli(E)`), binomial upper tail, disjoint-support Bernoulli
   factorization, and conditional independence across grid blocks/placements. -/

namespace JSP496

open scoped BigOperators
open OAI.LeanBlast.SecondKahnKalai
open GridParams (LocalVertex BlockPerm GridVertex)

attribute [local instance] Classical.propDecidable

noncomputable section

/-! ### Part 1: FiniteLaw transport, Fubini, and uniform-product helpers -/

theorem finiteLaw_pi_uniform_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (ω : ∀ i, A i) :
    (FiniteLaw.pi (fun i => FiniteLaw.uniform (A i))).weight ω =
      (FiniteLaw.uniform (∀ i, A i)).weight ω := by
  simp [FiniteLaw.uniform, Fintype.card_pi]

theorem finiteLaw_pi_uniform_prob {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (P : (∀ i, A i) → Prop) :
    (FiniteLaw.pi (fun i => FiniteLaw.uniform (A i))).prob P =
      (FiniteLaw.uniform (∀ i, A i)).prob P := by
  unfold FiniteLaw.prob
  apply Finset.sum_congr rfl
  intro ω _
  rw [finiteLaw_pi_uniform_weight]

theorem finiteLaw_uniform_prob_comp_equiv {Ω₁ Ω₂ : Type*}
    [Fintype Ω₁] [Nonempty Ω₁] [Fintype Ω₂] [Nonempty Ω₂]
    (e : Ω₁ ≃ Ω₂) (P : Ω₂ → Prop) :
    (FiniteLaw.uniform Ω₁).prob (fun ω => P (e ω)) = (FiniteLaw.uniform Ω₂).prob P := by
  unfold FiniteLaw.prob FiniteLaw.uniform
  dsimp only
  rw [Fintype.card_congr e]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private theorem prod_le_pow_card {ι : Type*} [DecidableEq ι] (T : Finset ι) (f : ι → ℝ) {q : ℝ}
    (h0 : ∀ i ∈ T, 0 ≤ f i) (hq : ∀ i ∈ T, f i ≤ q) :
    ∏ i ∈ T, f i ≤ q ^ T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have haq := hq a (Finset.mem_insert_self a s)
    have hs := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hq i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul haq hs (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (ha0.trans haq)

theorem exists_of_expectation_prob_le {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (μ : FiniteLaw Ω) (ν : FiniteLaw Γ) (P : Ω → Γ → Prop) {B : ℝ}
    (h : ν.expectation (fun γ => μ.prob (fun ω => P ω γ)) ≤ B) :
    ∃ ω : Ω, ν.prob (fun γ => P ω γ) ≤ B := by
  refine finiteLaw_exists_of_expectation_le μ (f := fun ω => ν.prob (fun γ => P ω γ)) ?_
  refine le_trans (le_of_eq ?_) h
  simp only [FiniteLaw.expectation, FiniteLaw.prob, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro γ _
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hp : P ω γ <;> simp [hp, mul_comm]

theorem prob_exists_pair_of_prod_le {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (μ : FiniteLaw Ω) (ν : FiniteLaw Γ) (P : Ω → Γ → Prop)
    (Bad : Γ → Prop) {B₁ B₂ : ℝ} (hB2 : 0 ≤ B₂)
    (h1 : ν.prob Bad ≤ B₁)
    (h2 : ∀ γ, ¬ Bad γ → μ.prob (fun ω => P ω γ) ≤ B₂) :
    ∃ ω : Ω, ν.prob (fun γ => P ω γ) ≤ B₁ + B₂ := by
  apply exists_of_expectation_prob_le μ ν P
  have hle : ∀ γ, μ.prob (fun ω => P ω γ) ≤ (if Bad γ then (1 : ℝ) else 0) + B₂ := by
    intro γ
    by_cases hb : Bad γ
    · rw [ite_eq_left hb]
      linarith [μ.prob_le_one (fun ω => P ω γ)]
    · rw [ite_eq_right hb, zero_add]
      exact h2 γ hb
  calc ν.expectation (fun γ => μ.prob (fun ω => P ω γ))
      ≤ ν.expectation (fun γ => (if Bad γ then (1 : ℝ) else 0) + B₂) := ν.expectation_mono hle
    _ = ν.prob Bad + B₂ := by
        rw [ν.expectation_add, ν.expectation_const, ← ν.prob_eq_expectation]
    _ ≤ B₁ + B₂ := by linarith

/-! ### Part 2: Exact permutation pullback vs. Bernoulli comparison (P03) -/

/-- Given `A, C ⊆ Fin n` with `A.card ≤ C.card`, some permutation sends `A` into `C`. -/
theorem exists_perm_image_subset {n : ℕ} {A C : Finset (Fin n)} (hAC : A.card ≤ C.card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ x ∈ A, σ x ∈ C := by
  obtain ⟨C', hC'sub, hC'card⟩ := Finset.exists_subset_card_eq hAC
  have he1 : Fintype.card {x // x ∈ A} = Fintype.card {x // x ∈ C'} := by simp [hC'card]
  have he2 : Fintype.card {x // x ∉ A} = Fintype.card {x // x ∉ C'} := by
    simp [Fintype.card_subtype_compl, hC'card]
  let f := Fintype.equivOfCardEq he1
  let g := Fintype.equivOfCardEq he2
  refine ⟨{
    toFun := fun x => if hx : x ∈ A then (f ⟨x, hx⟩).1 else (g ⟨x, hx⟩).1
    invFun := fun y => if hy : y ∈ C' then (f.symm ⟨y, hy⟩).1 else (g.symm ⟨y, hy⟩).1
    left_inv := fun x => by
      by_cases hx : x ∈ A
      · simp [hx, (f ⟨x, hx⟩).2]
      · simp [hx, (g ⟨x, hx⟩).2]
    right_inv := fun y => by
      by_cases hy : y ∈ C'
      · simp [hy, (f.symm ⟨y, hy⟩).2]
      · simp [hy, (g.symm ⟨y, hy⟩).2]
  }, fun x hx => by
    simp only [Equiv.coe_fn_mk, hx, ↓reduceDIte]
    exact hC'sub (f ⟨x, hx⟩).2⟩

/-- Pullback of a partitioned subset `A` along a family of within-class permutations `π`. -/
def sigmaPullback {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ι → ℕ}
    (π : ∀ i, Equiv.Perm (Fin (N i))) (A : Finset (Σ i, Fin (N i))) :
    Finset (Σ i, Fin (N i)) :=
  Finset.univ.filter fun x => ⟨x.1, π x.1 x.2⟩ ∈ A

/-- Slice of a subset of `Σ i, Fin (N i)` on class `i`. -/
def sigmaSlice {ι : Type*} [DecidableEq ι] {N : ι → ℕ} (A : Finset (Σ i, Fin (N i))) (i : ι) :
    Finset (Fin (N i)) :=
  Finset.univ.filter fun j => ⟨i, j⟩ ∈ A

/-- Monotonicity of uniform permutation pullback for increasing events. -/
theorem sigmaPullback_prob_mono {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ι → ℕ}
    {E : Finset (Σ i, Fin (N i)) → Prop}
    (hE : ∀ S T, S ⊆ T → E S → E T)
    {A C : Finset (Σ i, Fin (N i))}
    (hAC : ∀ i, (sigmaSlice A i).card ≤ (sigmaSlice C i).card) :
    (FiniteLaw.uniform (∀ i, Equiv.Perm (Fin (N i)))).prob (fun π => E (sigmaPullback π A)) ≤
      (FiniteLaw.uniform (∀ i, Equiv.Perm (Fin (N i)))).prob (fun π => E (sigmaPullback π C)) := by
  choose σ hσ using fun i => exists_perm_image_subset (hAC i)
  let shift' : (∀ i, Equiv.Perm (Fin (N i))) ≃ (∀ i, Equiv.Perm (Fin (N i))) :=
    { toFun := fun π i => (π i).trans (σ i).symm
      invFun := fun π i => (π i).trans (σ i)
      left_inv := fun π => by ext i j; simp
      right_inv := fun π => by ext i j; simp }
  rw [← finiteLaw_uniform_prob_comp_equiv shift' (fun π => E (sigmaPullback π A))]
  apply FiniteLaw.prob_mono
  intro π hπ
  apply hE (sigmaPullback (shift' π) A) (sigmaPullback π C) ?_ hπ
  rintro ⟨i, j⟩ hx
  rw [sigmaPullback, Finset.mem_filter] at hx ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  have hm : (shift' π i j) ∈ sigmaSlice A i :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩
  have hmc : σ i (shift' π i j) ∈ sigmaSlice C i := hσ i _ hm
  have hmem := (Finset.mem_filter.mp hmc).2
  simpa [shift'] using hmem

/-- **P03 (Core pullback-vs-Bernoulli inequality):** For any monotone event `E` on
    `Σ i, Fin (N i)` and any fixed pin set `A`,
    `P_Bern(∀ i, |A_i| ≤ |W_i|) * P_perm(E (pullback π A)) ≤ P_Bern(E)`. -/
theorem sigmaPullback_prob_mul_le_bernoulli {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : ι → ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {E : Finset (Σ i, Fin (N i)) → Prop}
    (hE : ∀ S T, S ⊆ T → E S → E T)
    (A : Finset (Σ i, Fin (N i))) :
    bernoulliProbability p (fun W : Finset (Σ i, Fin (N i)) =>
        ∀ i, (sigmaSlice A i).card ≤ (sigmaSlice W i).card) *
      (FiniteLaw.uniform (∀ i, Equiv.Perm (Fin (N i)))).prob (fun π => E (sigmaPullback π A)) ≤
      bernoulliProbability p E := by
  let μ := FiniteLaw.uniform (∀ i, Equiv.Perm (Fin (N i)))
  let ν := bernoulliLaw (X := Σ i, Fin (N i)) p hp0 hp1
  have hinv : ∀ π : ∀ i, Equiv.Perm (Fin (N i)),
      ν.prob (fun W => E (sigmaPullback π W)) = bernoulliProbability p E := by
    intro π
    let e : (Σ i, Fin (N i)) ≃ (Σ i, Fin (N i)) :=
      { toFun := fun x => ⟨x.1, (π x.1).symm x.2⟩
        invFun := fun x => ⟨x.1, π x.1 x.2⟩
        left_inv := fun ⟨i, j⟩ => by simp
        right_inv := fun ⟨i, j⟩ => by simp }
    change bernoulliProbability p _ = _
    unfold bernoulliProbability
    refine Finset.sum_equiv (Equiv.finsetCongr e) (fun _ => by simp) (fun W _ => ?_)
    have hw : bernoulliWeight p W = bernoulliWeight p (Equiv.finsetCongr e W) := by
      rw [bernoulliWeight_eq_pow, bernoulliWeight_eq_pow, Equiv.finsetCongr_apply, Finset.card_map]
    have heq : sigmaPullback π W = Equiv.finsetCongr e W := by
      ext ⟨i, j⟩
      simp only [sigmaPullback, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.finsetCongr_apply, Finset.mem_map, Equiv.toEmbedding_apply, e]
      constructor
      · intro h; exact ⟨⟨i, π i j⟩, h, by simp⟩
      · rintro ⟨⟨i', j'⟩, hm, h⟩
        simp only [Equiv.coe_fn_mk, Sigma.mk.inj_iff] at h
        rcases h with ⟨rfl, hj⟩
        have hj' : (π i').symm j' = j := eq_of_heq hj
        rw [← hj']
        simpa using hm
    dsimp only
    simp only [heq, hw]
  have hfub : bernoulliProbability p E =
      ν.expectation (fun W => μ.prob (fun π => E (sigmaPullback π W))) := by
    calc bernoulliProbability p E
        = μ.expectation (fun _ => bernoulliProbability p E) := (μ.expectation_const _).symm
      _ = μ.expectation (fun π => ν.prob (fun W => E (sigmaPullback π W))) := by
          apply Finset.sum_congr rfl; intro π _; dsimp only; rw [hinv π]
      _ = ν.expectation (fun W => μ.prob (fun π => E (sigmaPullback π W))) := by
          simp only [FiniteLaw.expectation, FiniteLaw.prob, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro W _
          apply Finset.sum_congr rfl; intro π _
          by_cases h : E (sigmaPullback π W) <;> simp [h, mul_comm]
  rw [hfub]
  let c := μ.prob (fun π => E (sigmaPullback π A))
  calc ν.prob (fun W => ∀ i, (sigmaSlice A i).card ≤ (sigmaSlice W i).card) * c
      = ν.expectation (fun W =>
          c * (if ∀ i, (sigmaSlice A i).card ≤ (sigmaSlice W i).card then (1 : ℝ) else 0)) := by
        rw [mul_comm, ν.prob_eq_expectation, ν.expectation_smul]
        congr 1; unfold FiniteLaw.expectation; apply Finset.sum_congr rfl; intro W _
        congr 1; by_cases h : ∀ i, (sigmaSlice A i).card ≤ (sigmaSlice W i).card <;> simp [h]
    _ ≤ ν.expectation (fun W => μ.prob (fun π => E (sigmaPullback π W))) := by
        apply ν.expectation_mono
        intro W
        by_cases hW : ∀ i, (sigmaSlice A i).card ≤ (sigmaSlice W i).card
        · rw [ite_eq_left hW, mul_one]
          exact sigmaPullback_prob_mono hE hW
        · rw [ite_eq_right hW, mul_zero]
          exact μ.prob_nonneg _

/-! ### Part 3: Specialized `BlockPerm` pullback comparison -/

/-- Pullback of physical class pin sets `Lp, Gp` along `π : BlockPerm b lc gc`. -/
def blockPermPullback {b lc : ℕ} {gc : Fin b → ℕ}
    (π : BlockPerm b lc gc)
    (Lp : Fin b → Finset (Fin lc)) (Gp : ∀ c : Fin b, Finset (Fin (gc c))) :
    Finset (LocalVertex b lc gc) :=
  Finset.univ.filter fun w => match w with
    | Sum.inl (c, i) => π.leaf c i ∈ Lp c
    | Sum.inr ⟨c, i⟩ => π.guard c i ∈ Gp c

theorem blockPermPullback_eq_blockEmbed (g : GridParams) {lc : ℕ} {gc : Fin g.b → ℕ}
    (p : Fin g.t) (x : g.Pt) (π : BlockPerm g.b lc gc)
    (T : Finset (g.GridVertex lc gc)) :
    Finset.univ.filter (fun w => g.blockEmbed p x π w ∈ T) =
      blockPermPullback π
        (fun c => Finset.univ.filter fun i => GridVertex.leaf x c i ∈ T)
        (fun c => Finset.univ.filter fun i =>
          GridVertex.guard c (g.guardPt p x c) (g.binFin p x) i ∈ T) := by
  ext w
  rw [blockPermPullback, Finset.mem_filter, Finset.mem_filter]
  rcases w with ⟨c, i⟩ | ⟨c, i⟩ <;> simp only [GridParams.blockEmbed, Finset.mem_filter, Finset.mem_univ, true_and]

def classSizes (b lc : ℕ) (gc : Fin b → ℕ) : Fin b ⊕ Fin b → ℕ
  | Sum.inl _ => lc
  | Sum.inr c => gc c

def localSigmaEquiv (b lc : ℕ) (gc : Fin b → ℕ) :
    LocalVertex b lc gc ≃ Σ s : Fin b ⊕ Fin b, Fin (classSizes b lc gc s) where
  toFun
    | Sum.inl (c, i) => ⟨Sum.inl c, i⟩
    | Sum.inr ⟨c, i⟩ => ⟨Sum.inr c, i⟩
  invFun
    | ⟨Sum.inl c, i⟩ => Sum.inl (c, i)
    | ⟨Sum.inr c, i⟩ => Sum.inr ⟨c, i⟩
  left_inv := by rintro (⟨c, i⟩ | ⟨c, i⟩) <;> rfl
  right_inv := by rintro ⟨_ | _, _⟩ <;> rfl

def blockPermSigmaEquiv (b lc : ℕ) (gc : Fin b → ℕ) :
    BlockPerm b lc gc ≃ ∀ s : Fin b ⊕ Fin b, Equiv.Perm (Fin (classSizes b lc gc s)) where
  toFun π
    | Sum.inl c => π.leaf c
    | Sum.inr c => π.guard c
  invFun f := ⟨fun c => f (Sum.inl c), fun c => f (Sum.inr c)⟩
  left_inv π := by cases π; rfl
  right_inv f := by funext s; cases s <;> rfl

instance instFintypeBlockPerm (b lc : ℕ) (gc : Fin b → ℕ) : Fintype (BlockPerm b lc gc) :=
  Fintype.ofEquiv _ (blockPermSigmaEquiv b lc gc).symm

instance instNonemptyBlockPerm (b lc : ℕ) (gc : Fin b → ℕ) : Nonempty (BlockPerm b lc gc) :=
  ⟨⟨fun _ => Equiv.refl _, fun _ => Equiv.refl _⟩⟩

/-- **P03 (`BlockPerm` form):** If each of the `2b` classes is nonempty, has pin fraction
    strictly below `p / 2` (e.g. `≤ p / 4`), and the sum of lower-tail Chernoff bounds
    `exp(-size * p / 8)` is at most `1 / 2`, then uniform `BlockPerm` pullback hits `H`
    with probability at most `2 * bernoulliProbability p (Hits H)`. -/
theorem blockPerm_hits_prob_le {b lc : ℕ} {gc : Fin b → ℕ}
    (H : SimpleGraph (LocalVertex b lc gc))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Lp : Fin b → Finset (Fin lc)) (Gp : ∀ c : Fin b, Finset (Fin (gc c)))
    (hL : ∀ c, ((Lp c).card : ℝ) < (lc : ℝ) * p / 2)
    (hG : ∀ c, ((Gp c).card : ℝ) < (gc c : ℝ) * p / 2)
    (htail : ∑ _c : Fin b, Real.exp (-((lc : ℝ) * p) / 8) +
             ∑ c : Fin b, Real.exp (-((gc c : ℝ) * p) / 8) ≤ 1 / 2) :
    (FiniteLaw.uniform (BlockPerm b lc gc)).prob (fun π => Hits H (blockPermPullback π Lp Gp)) ≤
      2 * bernoulliProbability p (Hits H) := by
  let N := classSizes b lc gc
  let eV := localSigmaEquiv b lc gc
  let eP := blockPermSigmaEquiv b lc gc
  let E : Finset (Σ s, Fin (N s)) → Prop := fun S => Hits H (S.map eV.symm.toEmbedding)
  have hE : ∀ S T, S ⊆ T → E S → E T := fun S T hST hS =>
    hits_mono hS (Finset.map_subset_map.mpr hST)
  let A : Finset (Σ s, Fin (N s)) :=
    Finset.univ.filter fun x => match x with
      | ⟨Sum.inl c, i⟩ => i ∈ Lp c
      | ⟨Sum.inr c, i⟩ => i ∈ Gp c
  have hAslice : ∀ s : Fin b ⊕ Fin b, ((sigmaSlice A s).card : ℝ) < (N s : ℝ) * p / 2 := by
    rintro (c | c)
    · have : sigmaSlice A (Sum.inl c) = Lp c := by ext i; simp [sigmaSlice, A]; exact Iff.rfl
      rw [this]; exact hL c
    · have : sigmaSlice A (Sum.inr c) = Gp c := by ext i; simp [sigmaSlice, A]; exact Iff.rfl
      rw [this]; exact hG c
  have hpull_eq : ∀ π : BlockPerm b lc gc,
      Hits H (blockPermPullback π Lp Gp) ↔ E (sigmaPullback (eP π) A) := by
    intro π
    suffices h : blockPermPullback π Lp Gp = (sigmaPullback (eP π) A).map eV.symm.toEmbedding by
      rw [h]
    ext (⟨c, i⟩ | ⟨c, i⟩)
    · simp only [blockPermPullback, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_map, Equiv.toEmbedding_apply, sigmaPullback, A, eV, localSigmaEquiv,
        eP, blockPermSigmaEquiv]
      constructor
      · intro h; exact ⟨⟨Sum.inl c, i⟩, h, rfl⟩
      · rintro ⟨⟨c' | c', i'⟩, hm, heq⟩
        · cases heq; exact hm
        · cases heq
    · simp only [blockPermPullback, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_map, Equiv.toEmbedding_apply, sigmaPullback, A, eV, localSigmaEquiv,
        eP, blockPermSigmaEquiv]
      constructor
      · intro h; exact ⟨⟨Sum.inr c, i⟩, h, rfl⟩
      · rintro ⟨⟨c' | c', i'⟩, hm, heq⟩
        · cases heq
        · cases heq; exact hm
  have hbern_eq : bernoulliProbability p E = bernoulliProbability p (Hits H) := by
    unfold bernoulliProbability
    refine Finset.sum_equiv (Equiv.finsetCongr eV.symm) (fun _ => by simp) (fun S _ => ?_)
    have hw : bernoulliWeight p S = bernoulliWeight p (Equiv.finsetCongr eV.symm S) := by
      rw [bernoulliWeight_eq_pow, bernoulliWeight_eq_pow, Equiv.finsetCongr_apply, Finset.card_map,
        Fintype.card_congr eV]
    rw [hw]; rfl
  let ν := bernoulliLaw (X := Σ s, Fin (N s)) p hp0 hp1
  have hgood : 1 / 2 ≤ ν.prob (fun W => ∀ s, (sigmaSlice A s).card ≤ (sigmaSlice W s).card) := by
    rw [show (fun W => ∀ s, (sigmaSlice A s).card ≤ (sigmaSlice W s).card) =
        (fun W => ¬ ∃ s, (sigmaSlice W s).card < (sigmaSlice A s).card) by
        funext W; simp [not_lt]]
    rw [ν.prob_compl]
    have hbad : ν.prob (fun W => ∃ s, (sigmaSlice W s).card < (sigmaSlice A s).card) ≤ 1 / 2 := by
      calc ν.prob (fun W => ∃ s, (sigmaSlice W s).card < (sigmaSlice A s).card)
          ≤ ∑ s : Fin b ⊕ Fin b, ν.prob (fun W => (sigmaSlice W s).card < (sigmaSlice A s).card) :=
            finiteLaw_prob_exists_le ν _
        _ ≤ ∑ s : Fin b ⊕ Fin b, Real.exp (-((N s : ℝ) * p) / 8) := by
            apply Finset.sum_le_sum
            intro s _
            let Cs : Finset (Σ t, Fin (N t)) :=
              Finset.univ.image (fun j : Fin (N s) => (⟨s, j⟩ : Σ t, Fin (N t)))
            have hCcard : Cs.card = N s := by
              rw [Finset.card_image_of_injective _ (fun a b h => by cases h; rfl),
                Finset.card_univ, Fintype.card_fin]
            have hWcard : ∀ W, (W ∩ Cs).card = (sigmaSlice W s).card := by
              intro W
              have heq : W ∩ Cs = (sigmaSlice W s).image
                  (fun j : Fin (N s) => (⟨s, j⟩ : Σ t, Fin (N t))) := by
                ext ⟨t, j⟩
                simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
                  Cs, sigmaSlice, Finset.mem_filter]
                constructor
                · rintro ⟨hw, ⟨j', hj'⟩⟩
                  cases hj'
                  exact ⟨j', hw, rfl⟩
                · rintro ⟨j', hw, hj'⟩
                  cases hj'
                  exact ⟨hw, j', rfl⟩
              rw [heq, Finset.card_image_of_injective _ (fun a b h => by cases h; rfl)]
            calc ν.prob (fun W => (sigmaSlice W s).card < (sigmaSlice A s).card)
                ≤ bernoulliProbability p (fun W => ((W ∩ Cs).card : ℝ) ≤ (Cs.card : ℝ) * p / 2) := by
                  apply ν.prob_mono
                  intro W hW
                  rw [hWcard W, hCcard]
                  have hWr : ((sigmaSlice W s).card : ℝ) < ((sigmaSlice A s).card : ℝ) :=
                    Nat.cast_lt.mpr hW
                  linarith [hAslice s]
              _ ≤ Real.exp (-((Cs.card : ℝ) * p) / 8) :=
                  bernoulli_card_inter_le_half_mean hp0 hp1 Cs
              _ = Real.exp (-((N s : ℝ) * p) / 8) := by rw [hCcard]
        _ = ∑ c : Fin b, Real.exp (-((lc : ℝ) * p) / 8) +
            ∑ c : Fin b, Real.exp (-((gc c : ℝ) * p) / 8) := Fintype.sum_sum_type _
        _ ≤ 1 / 2 := htail
    linarith
  have hmain := sigmaPullback_prob_mul_le_bernoulli hp0 hp1 hE A
  rw [hbern_eq] at hmain
  have hgood' : 1 / 2 ≤ bernoulliProbability p (fun W : Finset (Σ s, Fin (N s)) =>
      ∀ i, (sigmaSlice A i).card ≤ (sigmaSlice W i).card) := hgood
  have hrew : (FiniteLaw.uniform (BlockPerm b lc gc)).prob (fun π => Hits H (blockPermPullback π Lp Gp)) =
      (FiniteLaw.uniform (∀ s, Equiv.Perm (Fin (N s)))).prob (fun π => E (sigmaPullback π A)) := by
    rw [← finiteLaw_uniform_prob_comp_equiv eP]
    unfold FiniteLaw.prob
    apply Finset.sum_congr rfl
    intro π _
    dsimp only
    by_cases h : Hits H (blockPermPullback π Lp Gp)
    · rw [ite_eq_left h, ite_eq_left ((hpull_eq π).mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt (hpull_eq π).mpr h)]
  rw [hrew]
  have hnn : 0 ≤ (FiniteLaw.uniform (∀ s, Equiv.Perm (Fin (N s)))).prob
      (fun π => E (sigmaPullback π A)) := FiniteLaw.prob_nonneg _ _
  nlinarith

/-! ### Part 4: Binomial upper tail (4× mean) -/

/-- Chernoff upper tail: `P(|W ∩ S| ≥ 4 |S| p) ≤ exp(-|S| p)`. -/
theorem bernoulli_card_inter_ge_four_mean {X : Type*} [Fintype X] [DecidableEq X]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset X) :
    bernoulliProbability p (fun W => 4 * ((S.card : ℝ) * p) ≤ ((W ∩ S).card : ℝ)) ≤
      Real.exp (-((S.card : ℝ) * p)) := by
  let μ := bernoulliLaw (X := X) p hp0 hp1
  let m : ℝ := (S.card : ℝ) * p
  let f : Finset X → ℝ := fun W => Real.exp ((Real.log 2) * ((W ∩ S).card : ℝ))
  have hf_nn : ∀ W, 0 ≤ f W := fun _ => (Real.exp_pos _).le
  have ht_pos : 0 < Real.exp ((Real.log 2) * (4 * m)) := Real.exp_pos _
  have hmarkov : μ.prob (fun W => 4 * m ≤ ((W ∩ S).card : ℝ)) ≤
      μ.expectation f / Real.exp ((Real.log 2) * (4 * m)) := by
    calc μ.prob (fun W => 4 * m ≤ ((W ∩ S).card : ℝ))
        ≤ μ.prob (fun W => Real.exp ((Real.log 2) * (4 * m)) ≤ f W) := by
          apply μ.prob_mono
          intro W hW
          apply Real.exp_le_exp.mpr
          have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          nlinarith
      _ ≤ μ.expectation f / Real.exp ((Real.log 2) * (4 * m)) :=
          μ.prob_ge_le_expectation_div f hf_nn ht_pos
  have hf_prod : ∀ W, f W = ∏ x : X,
      if x ∈ S then (if decide (x ∈ W) then (2 : ℝ) else 1) else 1 := by
    intro W
    have hc : ((W ∩ S).card : ℝ) = ∑ x : X, if x ∈ S ∧ x ∈ W then (1 : ℝ) else 0 := by
      simp [Finset.sum_boole]
      congr 1; ext x; simp [and_comm]
    simp only [f, hc, Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro x _
    by_cases hxS : x ∈ S <;> by_cases hxW : x ∈ W <;> simp [hxS, hxW]
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hexp_f : μ.expectation f ≤ Real.exp m := by
    change bernoulliExpectation p f ≤ _
    rw [show f = (fun W => ∏ x : X,
        if x ∈ S then (if decide (x ∈ W) then (2 : ℝ) else 1) else 1) by funext W; exact hf_prod W]
    rw [bernoulliExpectation_product p (fun x b => if x ∈ S then (if b then (2 : ℝ) else 1) else 1)]
    calc ∏ x : X, (p * (if x ∈ S then (2 : ℝ) else 1) +
            (1 - p) * (if x ∈ S then (1 : ℝ) else 1))
        = ∏ x : X, (if x ∈ S then 1 + p else 1) := by
          apply Finset.prod_congr rfl
          intro x _
          by_cases hx : x ∈ S <;> simp [hx]; ring
      _ = (1 + p) ^ S.card := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
          congr 2; ext x; simp
      _ ≤ (Real.exp p) ^ S.card :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp p]) _
      _ = Real.exp m := by
          rw [← Real.exp_nat_mul]
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hm_nn : 0 ≤ m := mul_nonneg (Nat.cast_nonneg _) hp0
  calc bernoulliProbability p (fun W => 4 * m ≤ ((W ∩ S).card : ℝ))
      ≤ μ.expectation f / Real.exp ((Real.log 2) * (4 * m)) := hmarkov
    _ ≤ Real.exp m / Real.exp ((Real.log 2) * (4 * m)) :=
        div_le_div_of_nonneg_right hexp_f ht_pos.le
    _ = Real.exp (m - (Real.log 2) * (4 * m)) := (Real.exp_sub _ _).symm
    _ ≤ Real.exp (-m) := Real.exp_le_exp.mpr (by nlinarith)

/-! ### Part 5: Disjoint-support Bernoulli independence -/

private def finsetSplitEquiv {X : Type*} [Fintype X] [DecidableEq X] (A : Finset X) :
    Finset X ≃ Finset {x : X // x ∈ A} × Finset {x : X // x ∉ A} where
  toFun W := (Finset.univ.filter fun x => x.1 ∈ W, Finset.univ.filter fun x => x.1 ∈ W)
  invFun p := p.1.image Subtype.val ∪ p.2.image Subtype.val
  left_inv W := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hx : x ∈ A
    · constructor
      · rintro (⟨⟨y, _⟩, hy, rfl⟩ | ⟨⟨y, hny⟩, _, rfl⟩)
        · exact hy
        · exact (hny hx).elim
      · intro hw; exact Or.inl ⟨⟨x, hx⟩, hw, rfl⟩
    · constructor
      · rintro (⟨⟨y, hy⟩, _, rfl⟩ | ⟨⟨y, _⟩, hy, rfl⟩)
        · exact (hx hy).elim
        · exact hy
      · intro hw; exact Or.inr ⟨⟨x, hx⟩, hw, rfl⟩
  right_inv p := by
    apply Prod.ext
    · ext ⟨x, hx⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨⟨y, hy⟩, hm, heq⟩ | ⟨⟨y, hny⟩, _, heq⟩)
        · dsimp at heq; subst heq; exact hm
        · dsimp at heq; subst heq; exact (hny hx).elim
      · intro hm; exact Or.inl ⟨⟨x, hx⟩, hm, rfl⟩
    · ext ⟨x, hx⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨⟨y, hy⟩, _, heq⟩ | ⟨⟨y, hny⟩, hm, heq⟩)
        · dsimp at heq; subst heq; exact (hx hy).elim
        · dsimp at heq; subst heq; exact hm
      · intro hm; exact Or.inr ⟨⟨x, hx⟩, hm, rfl⟩

/-- Two Bernoulli events depending on `W ∩ A` and `W \ A` respectively are independent. -/
theorem bernoulliProbability_inter_sdiff {X : Type*} [Fintype X] [DecidableEq X]
    (p : ℝ) (A : Finset X) (P Q : Finset X → Prop)
    (hP : ∀ W, P W ↔ P (W ∩ A))
    (hQ : ∀ W, Q W ↔ Q (W \ A)) :
    bernoulliProbability p (fun W => P W ∧ Q W) =
      bernoulliProbability p P * bernoulliProbability p Q := by
  let e := finsetSplitEquiv A
  let P₁ : Finset {x : X // x ∈ A} → Prop := fun U => P (U.image Subtype.val)
  let Q₂ : Finset {x : X // x ∉ A} → Prop := fun V => Q (V.image Subtype.val)
  have hPeq : ∀ W, P W ↔ P₁ (e W).1 := by
    intro W
    rw [hP W]
    have : W ∩ A = (e W).1.image Subtype.val := by
      ext x; simp only [Finset.mem_inter, Finset.mem_image, e, finsetSplitEquiv,
        Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hw, ha⟩; exact ⟨⟨x, ha⟩, hw, rfl⟩
      · rintro ⟨⟨y, ha⟩, hw, rfl⟩; exact ⟨hw, ha⟩
    rw [this]
  have hQeq : ∀ W, Q W ↔ Q₂ (e W).2 := by
    intro W
    rw [hQ W]
    have : W \ A = (e W).2.image Subtype.val := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_image, e, finsetSplitEquiv,
        Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hw, ha⟩; exact ⟨⟨x, ha⟩, hw, rfl⟩
      · rintro ⟨⟨y, ha⟩, hw, rfl⟩; exact ⟨hw, ha⟩
    rw [this]
  have hwf : ∀ W, bernoulliWeight p W =
      bernoulliWeight p (e W).1 * bernoulliWeight p (e W).2 := by
    intro W
    unfold bernoulliWeight
    have h1 : ∏ x : {x : X // x ∈ A}, (if x ∈ (e W).1 then p else 1 - p) =
        ∏ x ∈ A, (if x ∈ W then p else 1 - p) := by
      rw [← Finset.prod_coe_sort A]
      apply Finset.prod_congr rfl
      intro x _; simp [e, finsetSplitEquiv]
    have h2 : ∏ x : {x : X // x ∉ A}, (if x ∈ (e W).2 then p else 1 - p) =
        ∏ x ∈ Finset.univ.filter (· ∉ A), (if x ∈ W then p else 1 - p) := by
      rw [← Finset.prod_coe_sort (Finset.univ.filter (· ∉ A))]
      refine Finset.prod_equiv
        { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          invFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } (fun _ => by simp) (fun x _ => ?_)
      simp [e, finsetSplitEquiv]
    rw [h1, h2]
    have hfa : Finset.univ.filter (· ∈ A) = A := by ext x; simp
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ A), hfa]
  have hsum : ∀ (R₁ : Finset {x : X // x ∈ A} → ℝ) (R₂ : Finset {x : X // x ∉ A} → ℝ),
      ∑ W : Finset X, bernoulliWeight p W * (R₁ (e W).1 * R₂ (e W).2) =
        (∑ U, bernoulliWeight p U * R₁ U) * (∑ V, bernoulliWeight p V * R₂ V) := by
    intro R₁ R₂
    rw [show (∑ W : Finset X, bernoulliWeight p W * (R₁ (e W).1 * R₂ (e W).2)) =
        ∑ uv : Finset {x : X // x ∈ A} × Finset {x : X // x ∉ A},
          (bernoulliWeight p uv.1 * R₁ uv.1) * (bernoulliWeight p uv.2 * R₂ uv.2) from
      Fintype.sum_equiv e _ _ (fun W => by rw [hwf W]; ring)]
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  have hp1 := hsum (fun U => if P₁ U then 1 else 0) (fun _ => 1)
  have hp2 := hsum (fun _ => 1) (fun V => if Q₂ V then 1 else 0)
  have hp12 := hsum (fun U => if P₁ U then 1 else 0) (fun V => if Q₂ V then 1 else 0)
  simp only [mul_one, bernoulliWeight_sum] at hp1 hp2
  have eP : bernoulliProbability p P = ∑ U, bernoulliWeight p U * (if P₁ U then 1 else 0) := by
    rw [← hp1, bernoulliProbability_eq_expectation]; unfold bernoulliExpectation
    apply Finset.sum_congr rfl; intro W _
    by_cases h : P W
    · simp [h, (hPeq W).mp h]
    · simp [h, mt (hPeq W).mpr h]
  have eQ : bernoulliProbability p Q = ∑ V, bernoulliWeight p V * (if Q₂ V then 1 else 0) := by
    rw [← one_mul (∑ V, _), ← hp2, bernoulliProbability_eq_expectation]; unfold bernoulliExpectation
    apply Finset.sum_congr rfl; intro W _
    by_cases h : Q W
    · simp [h, (hQeq W).mp h]
    · simp [h, mt (hQeq W).mpr h]
  have ePQ : bernoulliProbability p (fun W => P W ∧ Q W) =
      (∑ U, bernoulliWeight p U * (if P₁ U then 1 else 0)) *
      (∑ V, bernoulliWeight p V * (if Q₂ V then 1 else 0)) := by
    rw [← hp12, bernoulliProbability_eq_expectation]; unfold bernoulliExpectation
    apply Finset.sum_congr rfl; intro W _
    by_cases h1 : P W <;> by_cases h2 : Q W
    · simp [h1, h2, (hPeq W).mp h1, (hQeq W).mp h2]
    · simp [h1, h2, mt (hQeq W).mpr h2]
    · simp [h1, h2, mt (hPeq W).mpr h1]
    · simp [h1, h2, mt (hPeq W).mpr h1]
  rw [ePQ, eP, eQ]

/-- Independence of Bernoulli events supported on pairwise disjoint finsets. -/
theorem bernoulliProbability_forall_disjoint {X ι : Type*} [Fintype X] [DecidableEq X]
    [DecidableEq ι] (p : ℝ) (T : Finset ι) (supp : ι → Finset X)
    (P : ι → Finset X → Prop)
    (hdisj : (T : Set ι).PairwiseDisjoint supp)
    (hloc : ∀ i ∈ T, ∀ W, P i W ↔ P i (W ∩ supp i)) :
    bernoulliProbability p (fun W => ∀ i ∈ T, P i W) =
      ∏ i ∈ T, bernoulliProbability p (P i) := by
  induction T using Finset.induction_on with
  | empty =>
    simpa [bernoulliProbability] using bernoulliWeight_sum (X := X) p
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hdisj_s : (s : Set ι).PairwiseDisjoint supp :=
      hdisj.subset (Finset.subset_insert a s)
    have hloc_s : ∀ i ∈ s, ∀ W, P i W ↔ P i (W ∩ supp i) :=
      fun i hi => hloc i (Finset.mem_insert_of_mem hi)
    rw [← ih hdisj_s hloc_s]
    have hrew : (fun W => ∀ i ∈ insert a s, P i W) =
        (fun W => P a W ∧ ∀ i ∈ s, P i W) := by
      funext W; exact propext (Finset.forall_mem_insert a s (fun i => P i W))
    rw [hrew]
    refine bernoulliProbability_inter_sdiff p (supp a) (P a) (fun W => ∀ i ∈ s, P i W)
      (hloc a (Finset.mem_insert_self a s)) ?_
    intro W
    apply forall₂_congr
    intro i hi
    rw [hloc_s i hi W, hloc_s i hi (W \ supp a)]
    have hda : Disjoint (supp a) (supp i) :=
      hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
        (fun h => ha (h ▸ hi))
    have heq : (W \ supp a) ∩ supp i = W ∩ supp i := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      exact ⟨fun ⟨⟨hw, _⟩, hi⟩ => ⟨hw, hi⟩,
        fun ⟨hw, hi⟩ => ⟨⟨hw, Finset.disjoint_right.mp hda hi⟩, hi⟩⟩
    rw [heq]

/-- Union bound for at least `r` occurrences among pairwise-disjoint-support Bernoulli events. -/
theorem bernoulliProbability_card_filter_ge_of_disjoint {X ι : Type*} [Fintype X] [DecidableEq X]
    [DecidableEq ι] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset ι) (supp : ι → Finset X) (P : ι → Finset X → Prop)
    (hdisj : (S : Set ι).PairwiseDisjoint supp)
    (hloc : ∀ i ∈ S, ∀ W, P i W ↔ P i (W ∩ supp i))
    (r : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq : ∀ i ∈ S, bernoulliProbability p (P i) ≤ q) :
    bernoulliProbability p (fun W => r ≤ (S.filter fun i => P i W).card) ≤
      (2 : ℝ) ^ S.card * q ^ r := by
  let μ := bernoulliLaw (X := X) p hp0 hp1
  have h1 := finiteLaw_card_filter_ge_le μ S P r (q ^ r) (fun T hT => by
    obtain ⟨hTS, hTc⟩ := Finset.mem_powersetCard.mp hT
    change bernoulliProbability p (fun W => ∀ i ∈ T, P i W) ≤ q ^ r
    rw [bernoulliProbability_forall_disjoint p T supp P (hdisj.subset hTS)
      (fun i hi => hloc i (hTS hi)), ← hTc]
    exact prod_le_pow_card T (fun i => bernoulliProbability p (P i))
      (fun i _ => μ.prob_nonneg (P i)) (fun i hi => hq i (hTS hi)))
  exact h1.trans (mul_le_mul_of_nonneg_right (choose_le_two_pow S.card r) (pow_nonneg hq0 r))

/-- Union bound for at least `r` occurrences among independent product-law events. -/
theorem finiteLaw_pi_card_filter_ge_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (μ : ∀ i, FiniteLaw (A i)) (S : Finset ι) (P : ∀ i, A i → Prop) (r : ℕ)
    {q : ℝ} (hq0 : 0 ≤ q) (hq : ∀ i ∈ S, (μ i).prob (P i) ≤ q) :
    (FiniteLaw.pi μ).prob (fun ω => r ≤ (S.filter fun i => P i (ω i)).card) ≤
      (2 : ℝ) ^ S.card * q ^ r := by
  have h1 := finiteLaw_card_filter_ge_le (FiniteLaw.pi μ) S (fun i ω => P i (ω i)) r (q ^ r)
    (fun T hT => by
      obtain ⟨hTS, hTc⟩ := Finset.mem_powersetCard.mp hT
      rw [finiteLaw_pi_prob_forall_mem μ T P, ← hTc]
      exact prod_le_pow_card T (fun i => (μ i).prob (P i))
        (fun i _ => (μ i).prob_nonneg _) (fun i hi => hq i (hTS hi)))
  exact h1.trans (mul_le_mul_of_nonneg_right (choose_le_two_pow S.card r) (pow_nonneg hq0 r))

/-! ### Part 6: Counting helpers for placements and heavy blocks -/

/-- Markov counting: if the total count over `Fin t` is `< (t / 4) * D`, strictly fewer than
    `t / 4` indices have count `≥ D`. -/
theorem card_filter_ge_lt_of_sum_lt {t : ℕ} (f : Fin t → ℕ) {D α : ℝ}
    (hD : 0 < D) (hsum : (∑ p : Fin t, (f p : ℝ)) < α * D) :
    ((Finset.univ.filter fun p : Fin t => D ≤ (f p : ℝ)).card : ℝ) < α := by
  have h1 : ((Finset.univ.filter fun p : Fin t => D ≤ (f p : ℝ)).card : ℝ) * D ≤
      ∑ p : Fin t, (f p : ℝ) := by
    calc _ = ∑ _p ∈ Finset.univ.filter (fun p : Fin t => D ≤ (f p : ℝ)), D := by
            simp
      _ ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin t => D ≤ (f p : ℝ)), (f p : ℝ) :=
            Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2
      _ ≤ ∑ p : Fin t, (f p : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun p => Nat.cast_nonneg _
  nlinarith

/-- If three bad subsets of `Fin t` each have card strictly less than `t / 4` and `0 < t`,
    some index avoids all three (and a fourth empty set). -/
theorem exists_avoid_three_quarter {t : ℕ} (ht : 0 < t)
    {B₁ B₂ B₃ : Finset (Fin t)}
    (h1 : (B₁.card : ℝ) < (t : ℝ) / 4)
    (h2 : (B₂.card : ℝ) < (t : ℝ) / 4)
    (h3 : (B₃.card : ℝ) < (t : ℝ) / 4) :
    ∃ p : Fin t, p ∉ B₁ ∧ p ∉ B₂ ∧ p ∉ B₃ := by
  have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hu : ((B₁ ∪ B₂ ∪ B₃).card : ℝ) < (t : ℝ) := by
    have hc : (B₁ ∪ B₂ ∪ B₃).card ≤ B₁.card + B₂.card + B₃.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hcr : ((B₁ ∪ B₂ ∪ B₃).card : ℝ) ≤ (B₁.card : ℝ) + (B₂.card : ℝ) + (B₃.card : ℝ) := by
      exact_mod_cast hc
    linarith
  have hlt : (B₁ ∪ B₂ ∪ B₃).card < (Finset.univ : Finset (Fin t)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hu
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_union, not_or] at hp
  exact ⟨p, hp.1.1, hp.1.2, hp.2⟩

/-- Ceiling preserves exponential decay: for `c ≥ 0` and `r : ℝ`,
    `exp (-c * ⌈r⌉₊) ≤ exp (-c * r)`. -/
theorem exp_neg_mul_ceil_le {c : ℝ} (hc : 0 ≤ c) (r : ℝ) :
    Real.exp (-c * (⌈r⌉₊ : ℝ)) ≤ Real.exp (-c * r) :=
  Real.exp_le_exp.mpr (by nlinarith [Nat.le_ceil r])

end

end JSP496
