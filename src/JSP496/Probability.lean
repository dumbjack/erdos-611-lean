module

public import JSP496.Basic
public import OAI.Combinatorics.GraphThreshold.FiniteProbability
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/- P01–P03: finite probability, sampling without replacement, binomial/Chernoff bounds,
   and `hitWeight` bridge, reusing `OAI.LeanBlast.SecondKahnKalai.FiniteLaw`
   (from locked `openai/math` commit `d8a83e95f2784780115951f4e26343f0de305676`). -/

namespace JSP496

open scoped BigOperators
open OAI.LeanBlast.SecondKahnKalai

attribute [local instance] Classical.propDecidable

noncomputable section

/-! ### Part 1: FiniteLaw helpers (union bound, existence, product independence) -/

theorem finiteLaw_prob_exists_mem_le {Ω ι : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω) (S : Finset ι) (P : ι → Ω → Prop) :
    μ.prob (fun ω => ∃ i ∈ S, P i ω) ≤ ∑ i ∈ S, μ.prob (P i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 : μ.prob (fun ω => ∃ i ∈ insert a s, P i ω) ≤
        μ.prob (fun ω => P a ω ∨ ∃ i ∈ s, P i ω) :=
      μ.prob_mono fun ω ⟨i, hi, hPi⟩ => by
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact Or.inl hPi
        · exact Or.inr ⟨i, his, hPi⟩
    exact (h1.trans (μ.prob_union_le _ _)).trans (add_le_add le_rfl ih)

theorem finiteLaw_prob_exists_le {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (μ : FiniteLaw Ω) (P : ι → Ω → Prop) :
    μ.prob (fun ω => ∃ i, P i ω) ≤ ∑ i, μ.prob (P i) := by
  simpa using finiteLaw_prob_exists_mem_le μ Finset.univ P

theorem finiteLaw_exists_not_of_prob_lt_one {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω) {P : Ω → Prop} (h : μ.prob P < 1) :
    ∃ ω : Ω, ¬ P ω := by
  by_contra hall
  push Not at hall
  have h1 : μ.prob P = 1 := by
    rw [← μ.prob_true]
    exact le_antisymm (μ.prob_mono fun _ _ => trivial) (μ.prob_mono fun ω _ => hall ω)
  linarith

theorem finiteLaw_exists_of_expectation_le {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω) {f : Ω → ℝ} {c : ℝ} (h : μ.expectation f ≤ c) :
    ∃ ω : Ω, f ω ≤ c := by
  by_contra hall
  push Not at hall
  have hlt : μ.prob (fun ω => c < f ω) = 1 := by
    have h1 := μ.prob_mono (P := fun _ => True) (Q := fun ω => c < f ω) (fun ω _ => hall ω)
    exact le_antisymm (μ.prob_le_one _) (by simpa using h1)
  have hstrict : c < μ.expectation f := by
    have hpos : 0 < μ.expectation (fun ω => f ω - c) := by
      have hne : ∃ ω, 0 < μ.weight ω := by
        by_contra h0
        push Not at h0
        have : ∑ ω : Ω, μ.weight ω = 0 :=
          Finset.sum_eq_zero fun ω _ => le_antisymm (h0 ω) (μ.nonneg ω)
        linarith [μ.total]
      obtain ⟨ω₀, hω₀⟩ := hne
      unfold FiniteLaw.expectation
      exact Finset.sum_pos' (fun ω _ => mul_nonneg (μ.nonneg ω) (sub_nonneg.mpr (hall ω).le))
        ⟨ω₀, Finset.mem_univ _, mul_pos hω₀ (sub_pos.mpr (hall ω₀))⟩
    rw [μ.expectation_sub, μ.expectation_const] at hpos
    linarith
  linarith

theorem finiteLaw_expectation_sum_mem {Ω ι : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω) (S : Finset ι) (f : ι → Ω → ℝ) :
    μ.expectation (fun ω => ∑ i ∈ S, f i ω) = ∑ i ∈ S, μ.expectation (f i) := by
  simp only [FiniteLaw.expectation, Finset.mul_sum]
  exact Finset.sum_comm

theorem finiteLaw_pi_expectation_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (μ : ∀ i, FiniteLaw (A i)) (f : ∀ i, A i → ℝ) :
    (FiniteLaw.pi μ).expectation (fun ω => ∏ i, f i (ω i)) =
      ∏ i, (μ i).expectation (f i) := by
  simp only [FiniteLaw.expectation, FiniteLaw.pi_weight, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => (μ i).weight a * f i a)).symm

theorem finiteLaw_pi_prob_forall_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (μ : ∀ i, FiniteLaw (A i)) (S : Finset ι) (P : ∀ i, A i → Prop) :
    (FiniteLaw.pi μ).prob (fun ω => ∀ i ∈ S, P i (ω i)) =
      ∏ i ∈ S, (μ i).prob (P i) := by
  rw [(FiniteLaw.pi μ).prob_eq_expectation]
  have hind : ∀ ω : ∀ i, A i,
      (if ∀ i ∈ S, P i (ω i) then (1 : ℝ) else 0) =
        ∏ i : ι, if i ∈ S then (if P i (ω i) then (1 : ℝ) else 0) else 1 := by
    intro ω
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_boole]
    by_cases h : ∀ i ∈ S, P i (ω i)
    · rw [ite_eq_left h, ite_eq_left]
      intro i hi
      exact h i (Finset.mem_filter.mp hi).2
    · rw [ite_eq_right h, ite_eq_right]
      intro hall
      exact h fun i hi => hall i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  trans (FiniteLaw.pi μ).expectation
      (fun ω => ∏ i : ι, if i ∈ S then (if P i (ω i) then (1 : ℝ) else 0) else 1)
  · unfold FiniteLaw.expectation
    apply Finset.sum_congr rfl
    intro ω _; congr 1; dsimp only
    rw [← hind ω]; congr 1
  rw [finiteLaw_pi_expectation_prod μ (fun i a => if i ∈ S then (if P i a then (1 : ℝ) else 0) else 1)]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
  have h1 : ∏ i ∈ Finset.univ.filter (· ∈ S),
      (μ i).expectation (fun a => if i ∈ S then (if P i a then (1 : ℝ) else 0) else 1) =
      ∏ i ∈ S, (μ i).prob (P i) := by
    have hfs : Finset.univ.filter (· ∈ S) = S := by ext i; simp
    rw [hfs]
    apply Finset.prod_congr rfl
    intro i hi
    simp only [hi, ite_true, ← FiniteLaw.prob_eq_expectation]
  have h2 : ∏ i ∈ Finset.univ.filter (fun x => x ∉ S),
      (μ i).expectation (fun a => if i ∈ S then (if P i a then (1 : ℝ) else 0) else 1) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    have hni : i ∉ S := (Finset.mem_filter.mp hi).2
    simp only [hni, ite_false]
    exact (μ i).expectation_const 1
  rw [h1, h2, mul_one]

/-- Generic union bound for "at least `r` bad events occur" given `r`-wise correlation `≤ q^r`. -/
theorem finiteLaw_card_filter_ge_le {Ω ι : Type*} [Fintype Ω] [DecidableEq ι]
    (μ : FiniteLaw Ω) (S : Finset ι) (P : ι → Ω → Prop) (r : ℕ) (q : ℝ)
    (hcorr : ∀ T ∈ S.powersetCard r, μ.prob (fun ω => ∀ i ∈ T, P i ω) ≤ q) :
    μ.prob (fun ω => r ≤ (S.filter fun i => P i ω).card) ≤ (Nat.choose S.card r : ℝ) * q := by
  have himp : ∀ ω, r ≤ (S.filter fun i => P i ω).card →
      ∃ T ∈ S.powersetCard r, ∀ i ∈ T, P i ω := by
    intro ω hω
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hω
    refine ⟨T, Finset.mem_powersetCard.mpr ⟨fun x hx => (Finset.mem_filter.mp (hTsub hx)).1, hTcard⟩,
      fun i hi => (Finset.mem_filter.mp (hTsub hi)).2⟩
  calc μ.prob (fun ω => r ≤ (S.filter fun i => P i ω).card)
      ≤ μ.prob (fun ω => ∃ T ∈ S.powersetCard r, ∀ i ∈ T, P i ω) := μ.prob_mono himp
    _ ≤ ∑ T ∈ S.powersetCard r, μ.prob (fun ω => ∀ i ∈ T, P i ω) :=
        finiteLaw_prob_exists_mem_le μ _ _
    _ ≤ ∑ _T ∈ S.powersetCard r, q := Finset.sum_le_sum hcorr
    _ = (Nat.choose S.card r : ℝ) * q := by
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

/-- Bridge between `hitWeight` and OAI's `bernoulliProbability`. -/
theorem bernoulliWeight_eq_pow {X : Type*} [Fintype X] [DecidableEq X]
    (p : ℝ) (W : Finset X) :
    bernoulliWeight p W = p ^ W.card * (1 - p) ^ (Fintype.card X - W.card) := by
  unfold bernoulliWeight
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : (Finset.univ.filter (· ∈ W)).card = W.card := by
    congr 1; ext x; simp
  have h2 : (Finset.univ.filter (· ∉ W)).card = Fintype.card X - W.card := by
    have : Finset.univ.filter (· ∉ W) = Finset.univ \ W := by ext x; simp
    rw [this, Finset.card_sdiff_of_subset (Finset.subset_univ W), Finset.card_univ]
  rw [h1, h2]

theorem hitWeight_eq_bernoulliProbability {n : ℕ} (G : SimpleGraph (Fin n)) (p : ℝ) :
    hitWeight G p = bernoulliProbability p (Hits G) := by
  unfold hitWeight bernoulliProbability
  apply Finset.sum_congr rfl
  intro T _
  rw [bernoulliWeight_eq_pow, Fintype.card_fin]

/-- Partition-pushforward for Bernoulli: if each coarse element `i : ι` is damaged iff
    some member of disjoint nonempty blocks `B i` is pinned, then damage probabilities
    of any subset of coarse elements multiply cleanly via `bernoulliExpectation_product`. -/
theorem bernoulliProbability_disjoint_sets {X : Type*} [Fintype X] [DecidableEq X]
    (p : ℝ) (A : Finset X) :
    bernoulliProbability p (fun W => Disjoint A W) = (1 - p) ^ A.card := by
  rw [bernoulliProbability_eq_expectation]
  have hind : ∀ W : Finset X,
      (if Disjoint A W then (1 : ℝ) else 0) =
        ∏ x : X, if x ∈ A then (if decide (x ∈ W) then (0 : ℝ) else 1) else 1 := by
    intro W
    by_cases h : Disjoint A W
    · rw [ite_eq_left h]
      symm; apply Finset.prod_eq_one
      intro x _
      by_cases hx : x ∈ A
      · have hxw : x ∉ W := Finset.disjoint_left.mp h hx
        simp [hx, hxw]
      · simp [hx]
    · rw [ite_eq_right h]
      rw [Finset.not_disjoint_iff] at h
      obtain ⟨x, hxA, hxW⟩ := h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hxA, hxW])
  trans bernoulliExpectation p
      (fun W => ∏ x : X, if x ∈ A then (if decide (x ∈ W) then (0 : ℝ) else 1) else 1)
  · unfold bernoulliExpectation
    apply Finset.sum_congr rfl
    intro W _; congr 1; dsimp only
    rw [← hind W]; congr 1
  rw [bernoulliExpectation_product p (fun x b => if x ∈ A then (if b then (0 : ℝ) else 1) else 1)]
  calc ∏ x : X, (p * (if x ∈ A then (0 : ℝ) else 1) +
        (1 - p) * (if x ∈ A then (1 : ℝ) else 1))
      = ∏ x : X, (if x ∈ A then 1 - p else 1) := by
        apply Finset.prod_congr rfl
        intro x _
        by_cases hx : x ∈ A <;> simp [hx]
    _ = (1 - p) ^ A.card := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        congr 2; ext x; simp

/-- Bernoulli independence on a family of pairwise disjoint supports (block events). -/
theorem bernoulliProbability_exists_mem_le {X : Type*} [Fintype X] [DecidableEq X]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset X) :
    bernoulliProbability p (fun W => ∃ x ∈ A, x ∈ W) ≤ (A.card : ℝ) * p := by
  let μ := bernoulliLaw (X := X) p hp0 hp1
  calc bernoulliProbability p (fun W => ∃ x ∈ A, x ∈ W)
      = μ.prob (fun W => ∃ x ∈ A, x ∈ W) := rfl
    _ ≤ ∑ x ∈ A, μ.prob (fun W => x ∈ W) := finiteLaw_prob_exists_mem_le μ A _
    _ = ∑ _x ∈ A, p := by
        apply Finset.sum_congr rfl
        intro x _
        simpa [μ] using bernoulliProbability_subset (X := X) p {x}
    _ = (A.card : ℝ) * p := by simp

/-! ### Part 2: Elementary combinatorial & analytic inequalities -/

theorem one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]

theorem choose_le_exp_pow (n k : ℕ) (hk : 1 ≤ k) :
    (Nat.choose n k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hfac : (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) ≤ (n : ℝ) ^ k := by
    exact_mod_cast (by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n k)
  have hfacpos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hexp : (k : ℝ) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.pow_div_factorial_le_exp (k : ℝ) hkpos.le k
  have hexpk : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexpk] at hexp
  have h1 : (Nat.choose n k : ℝ) ≤ (n : ℝ) ^ k / (Nat.factorial k : ℝ) :=
    (le_div_iff₀ hfacpos).mpr hfac
  have h2 : (n : ℝ) ^ k / (Nat.factorial k : ℝ) =
      ((k : ℝ) ^ k / (Nat.factorial k : ℝ)) * ((n : ℝ) / (k : ℝ)) ^ k := by
    rw [div_pow]; field_simp
  calc (Nat.choose n k : ℝ)
      ≤ ((k : ℝ) ^ k / (Nat.factorial k : ℝ)) * ((n : ℝ) / (k : ℝ)) ^ k := h2 ▸ h1
    _ ≤ (Real.exp 1) ^ k * ((n : ℝ) / (k : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_right hexp (by positivity)
    _ = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
        rw [← mul_pow, mul_div_assoc']

/-- Also valid for `k = 0` when expressed via `Nat.choose n k ≤ (e * n / k)^k` doesn't divide by 0;
    this trivial bound handles `0 < x` and `k ≤ x` simultaneously. -/
theorem choose_le_two_pow (n k : ℕ) : (Nat.choose n k : ℝ) ≤ (2 : ℝ) ^ n := by
  exact_mod_cast (by
    calc Nat.choose n k ≤ ∑ i ∈ Finset.range (n + 1), Nat.choose n i := by
          by_cases h : k ≤ n
          · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
          · simp [Nat.choose_eq_zero_of_lt (by omega : n < k)]
      _ = 2 ^ n := Nat.sum_range_choose n)

/-! ### Part 3: P02 — Sampling without replacement (subsets and permutations) -/

theorem card_powersetCard_filter_subset {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (S : Finset α) :
    ((Finset.univ.powersetCard k).filter fun T => S ⊆ T).card =
      if S.card ≤ k then Nat.choose (Fintype.card α - S.card) (k - S.card) else 0 := by
  by_cases hsk : S.card ≤ k
  · rw [ite_eq_left hsk]
    have hcard : (Finset.univ \ S).card = Fintype.card α - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
    rw [← hcard, ← Finset.card_powersetCard]
    apply Finset.card_bij (fun T _ => T \ S)
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ T) subset_rfl, ?_⟩
      rw [Finset.card_sdiff_of_subset hT.2, hT.1.2]
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 : S ⊆ T₁ := (Finset.mem_filter.mp hT₁).2
      have h2 : S ⊆ T₂ := (Finset.mem_filter.mp hT₂).2
      rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
    · intro U hU
      simp only [Finset.mem_powersetCard] at hU
      refine ⟨U ∪ S, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard]
        have hdisj : Disjoint U S := Finset.disjoint_left.mpr fun x hx =>
          (Finset.mem_sdiff.mp (hU.1 hx)).2
        refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
        rw [Finset.card_union_of_disjoint hdisj, hU.2]; omega
      · ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hx | hx, hnx⟩
          · exact hx
          · exact absurd hx hnx
        · intro hx
          exact ⟨Or.inl hx, (Finset.mem_sdiff.mp (hU.1 hx)).2⟩
  · rw [ite_eq_right hsk, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro T hT hST
    have hc := Finset.card_le_card hST
    rw [(Finset.mem_powersetCard.mp hT).2] at hc
    omega

theorem descFactorial_div_le_pow (a N s : ℕ) (haN : a ≤ N) (hN : 0 < N) :
    (a.descFactorial s : ℝ) / (N.descFactorial s : ℝ) ≤ ((a : ℝ) / (N : ℝ)) ^ s := by
  induction s generalizing a N with
  | zero => simp
  | succ s ih =>
    by_cases h1 : N = 1
    · subst h1
      have h0 : a = 0 ∨ a = 1 := by omega
      rcases h0 with rfl | rfl
      · simp [Nat.descFactorial_succ]
      · cases s with
        | zero => simp
        | succ s => simp
    · obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
      have hN1 : 0 < N' := by omega
      cases a with
      | zero => simp [Nat.descFactorial_succ]
      | succ a' =>
        have haN' : a' ≤ N' := by omega
        have hstep := ih a' N' haN' hN1
        rw [Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ]
        have hfrac : ((a' : ℝ) / (N' : ℝ)) ≤ (((a' + 1 : ℕ) : ℝ) / ((N' + 1 : ℕ) : ℝ)) := by
          rw [div_le_div_iff₀ (by exact_mod_cast hN1) (by positivity)]
          have hle : (a' : ℝ) ≤ (N' : ℝ) := by exact_mod_cast haN'
          push_cast; nlinarith
        have hstep2 : (a'.descFactorial s : ℝ) / (N'.descFactorial s : ℝ) ≤
            (((a' + 1 : ℕ) : ℝ) / ((N' + 1 : ℕ) : ℝ)) ^ s :=
          hstep.trans (pow_le_pow_left₀ (by positivity) hfrac s)
        push_cast
        calc ((a' + 1 : ℝ) * (a'.descFactorial s : ℝ)) /
              ((N' + 1 : ℝ) * (N'.descFactorial s : ℝ))
            = ((a' + 1 : ℝ) / (N' + 1 : ℝ)) *
              ((a'.descFactorial s : ℝ) / (N'.descFactorial s : ℝ)) := by
              rw [mul_div_mul_comm]
          _ ≤ ((a' + 1 : ℝ) / (N' + 1 : ℝ)) * (((a' + 1 : ℝ) / (N' + 1 : ℝ)) ^ s) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              simpa using hstep2
          _ = ((a' + 1 : ℝ) / (N' + 1 : ℝ)) ^ (s + 1) := by ring

theorem P02_without_replacement (N k : ℕ) (S : Finset (Fin N))
    (hN : 0 < N) (hk : k ≤ N) :
    (((Finset.univ.powersetCard k).filter fun T : Finset (Fin N) => S ⊆ T).card : ℝ) /
      (Nat.choose N k : ℝ) ≤ ((k : ℝ) / (N : ℝ)) ^ S.card := by
  rw [card_powersetCard_filter_subset, Fintype.card_fin]
  split_ifs with hsk
  · have hpos : (0 : ℝ) < (Nat.choose N k : ℝ) := by
      exact_mod_cast Nat.choose_pos hk
    have hNfac : (Nat.choose N k : ℝ) * (Nat.factorial k : ℝ) = (N.descFactorial k : ℝ) := by
      exact_mod_cast (by rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose])
    have hid : Nat.choose (N - S.card) (k - S.card) * N.descFactorial S.card =
        Nat.choose N k * k.descFactorial S.card := by
      -- Use factorial identity directly
      have h2 := Nat.choose_mul_factorial_mul_factorial hk
      have h3 := Nat.choose_mul_factorial_mul_factorial (show k - S.card ≤ N - S.card by omega)
      have h4 : k.descFactorial S.card * (k - S.card).factorial = k.factorial := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm S.card.factorial]
        exact Nat.choose_mul_factorial_mul_factorial hsk
      have h5 : N.descFactorial S.card * (N - S.card).factorial = N.factorial := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm S.card.factorial]
        exact Nat.choose_mul_factorial_mul_factorial (show S.card ≤ N by omega)
      have h6 : N - S.card - (k - S.card) = N - k := by omega
      rw [h6] at h3
      have hpos1 : 0 < (k - S.card).factorial * (N - k).factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      have hpos2 : 0 < k.factorial := Nat.factorial_pos k
      -- Multiply both sides by (k - s)! * (N - k)! * k!
      apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hpos1 hpos2)
      calc Nat.choose (N - S.card) (k - S.card) * N.descFactorial S.card *
              ((k - S.card).factorial * (N - k).factorial * k.factorial)
          = (Nat.choose (N - S.card) (k - S.card) * (k - S.card).factorial * (N - k).factorial) *
              N.descFactorial S.card * k.factorial := by ring
        _ = (N - S.card).factorial * N.descFactorial S.card * k.factorial := by rw [h3]
        _ = N.factorial * k.factorial := by rw [mul_comm (N - S.card).factorial, h5]
        _ = (Nat.choose N k * k.factorial * (N - k).factorial) * k.factorial := by rw [h2]
        _ = Nat.choose N k * k.factorial * (N - k).factorial *
              (k.descFactorial S.card * (k - S.card).factorial) := by rw [h4]
        _ = Nat.choose N k * k.descFactorial S.card *
              ((k - S.card).factorial * (N - k).factorial * k.factorial) := by ring
    have hNdpos : (0 : ℝ) < (N.descFactorial S.card : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (show S.card ≤ N by omega)
    have hreq : (Nat.choose (N - S.card) (k - S.card) : ℝ) / (Nat.choose N k : ℝ) =
        (k.descFactorial S.card : ℝ) / (N.descFactorial S.card : ℝ) := by
      rw [div_eq_div_iff hpos.ne' hNdpos.ne']
      exact_mod_cast (by linarith [hid, mul_comm (Nat.choose N k) (k.descFactorial S.card)])
    rw [hreq]
    exact descFactorial_div_le_pow k N S.card hk hN
  · simp; positivity

/-- Dual form of P02: choosing a uniform `s`-subset `T` of `Fin N`, the probability that
    `T ⊆ A` is at most `(A.card / N)^s`. -/
theorem P02_subset_into_target {N : ℕ} (hN : 0 < N) (s : ℕ) (hs : s ≤ N) (A : Finset (Fin N)) :
    (((Finset.univ.powersetCard s).filter fun T : Finset (Fin N) => T ⊆ A).card : ℝ) /
      (Nat.choose N s : ℝ) ≤ ((A.card : ℝ) / (N : ℝ)) ^ s := by
  have hfilt : (Finset.univ.powersetCard s).filter (fun T : Finset (Fin N) => T ⊆ A) =
      A.powersetCard s := by
    ext T; simp [Finset.mem_powersetCard, and_comm]
  rw [hfilt, Finset.card_powersetCard]
  have hpos : (0 : ℝ) < (Nat.choose N s : ℝ) := by exact_mod_cast Nat.choose_pos hs
  have hspos : (0 : ℝ) < (Nat.factorial s : ℝ) := by exact_mod_cast Nat.factorial_pos s
  have h1 : (Nat.choose A.card s : ℝ) * (Nat.factorial s : ℝ) = (A.card.descFactorial s : ℝ) := by
    exact_mod_cast (by rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose])
  have h2 : (Nat.choose N s : ℝ) * (Nat.factorial s : ℝ) = (N.descFactorial s : ℝ) := by
    exact_mod_cast (by rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose])
  have hNdne : (N.descFactorial s : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hs)).ne'
  have hreq : (Nat.choose A.card s : ℝ) / (Nat.choose N s : ℝ) =
      (A.card.descFactorial s : ℝ) / (N.descFactorial s : ℝ) := by
    rw [div_eq_div_iff hpos.ne' hNdne, ← h1, ← h2]; ring
  rw [hreq]
  exact descFactorial_div_le_pow A.card N s (by simpa using Finset.card_le_univ A) hN

/-- Exact counting for a uniform random bijection `π : Equiv.Perm (Fin N)` sending `S` into `A`. -/
theorem perm_image_subset_prob {N : ℕ} (hN : 0 < N) (S A : Finset (Fin N)) :
    (FiniteLaw.uniform (Equiv.Perm (Fin N))).prob (fun π => ∀ x ∈ S, π x ∈ A) ≤
      ((A.card : ℝ) / (N : ℝ)) ^ S.card := by
  rw [FiniteLaw.uniform_prob]
  -- Each π with π(S) ⊆ A maps to T = S.image π ∈ A.powersetCard S.card;
  -- each such T has exactly S.card! * (N - S.card)! permutations sending S onto T.
  let fiber : Finset (Fin N) → Finset (Equiv.Perm (Fin N)) :=
    fun T => Finset.univ.filter fun π => S.image π = T
  have hfilt : (Finset.univ.filter fun π : Equiv.Perm (Fin N) => ∀ x ∈ S, π x ∈ A) =
      (A.powersetCard S.card).biUnion fiber := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, fiber]
    constructor
    · intro h
      refine ⟨S.image π, ⟨Finset.image_subset_iff.mpr h, Finset.card_image_of_injective S π.injective⟩, rfl⟩
    · rintro ⟨T, ⟨hTA, _⟩, rfl⟩ x hx
      exact hTA (Finset.mem_image_of_mem π hx)
  have hdisj : (A.powersetCard S.card : Set (Finset (Fin N))).PairwiseDisjoint fiber := by
    intro T₁ _ T₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro π h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hfiber_card : ∀ T ∈ Finset.univ.powersetCard S.card,
      (fiber T).card = S.card.factorial * (N - S.card).factorial := by
    intro T hT
    have hTc : T.card = S.card := (Finset.mem_powersetCard.mp hT).2
    have heST : Fintype.card {x // x ∈ S} = Fintype.card {x // x ∈ T} := by simp [hTc]
    have hcompS : Fintype.card {x // x ∉ S} = N - S.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    have hcompT : Fintype.card {x // x ∉ T} = N - S.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hTc]
    let e : {π : Equiv.Perm (Fin N) // S.image π = T} ≃
        ({x // x ∈ S} ≃ {x // x ∈ T}) × ({x // x ∉ S} ≃ {x // x ∉ T}) :=
      { toFun := fun ⟨π, hπ⟩ =>
          ⟨{ toFun := fun ⟨x, hx⟩ => ⟨π x, hπ ▸ Finset.mem_image_of_mem π hx⟩
             invFun := fun ⟨y, hy⟩ => ⟨π.symm y, by
               rw [← hπ, Finset.mem_image] at hy
               obtain ⟨x, hx, rfl⟩ := hy; simpa using hx⟩
             left_inv := fun ⟨x, _⟩ => by ext; simp
             right_inv := fun ⟨y, _⟩ => by ext; simp },
           { toFun := fun ⟨x, hx⟩ => ⟨π x, by
               intro hy; rw [← hπ, Finset.mem_image] at hy
               obtain ⟨x', hx', hxx'⟩ := hy; exact hx (π.injective hxx' ▸ hx')⟩
             invFun := fun ⟨y, hy⟩ => ⟨π.symm y, by
               intro hx; exact hy (hπ ▸ Finset.mem_image.mpr ⟨π.symm y, hx, by simp⟩)⟩
             left_inv := fun ⟨x, _⟩ => by ext; simp
             right_inv := fun ⟨y, _⟩ => by ext; simp }⟩
        invFun := fun ⟨f, g⟩ =>
          ⟨{ toFun := fun x => if hx : x ∈ S then (f ⟨x, hx⟩).1 else (g ⟨x, hx⟩).1
             invFun := fun y => if hy : y ∈ T then (f.symm ⟨y, hy⟩).1 else (g.symm ⟨y, hy⟩).1
             left_inv := fun x => by
               by_cases hx : x ∈ S
               · simp [hx, (f ⟨x, hx⟩).2]
               · simp [hx, (g ⟨x, hx⟩).2]
             right_inv := fun y => by
               by_cases hy : y ∈ T
               · simp [hy, (f.symm ⟨y, hy⟩).2]
               · simp [hy, (g.symm ⟨y, hy⟩).2] },
           by
             ext y
             simp only [Finset.mem_image, Equiv.coe_fn_mk]
             constructor
             · rintro ⟨x, hx, rfl⟩; simp [hx, (f ⟨x, hx⟩).2]
             · intro hy; exact ⟨(f.symm ⟨y, hy⟩).1, (f.symm ⟨y, hy⟩).2, by simp [(f.symm ⟨y, hy⟩).2]⟩⟩
        left_inv := fun ⟨π, _⟩ => by
          ext x; by_cases hx : x ∈ S <;> simp
        right_inv := fun ⟨f, g⟩ => by
          apply Prod.ext
          · ext ⟨x, hx⟩; simp
          · ext ⟨x, hx⟩; dsimp; simp [hx] }
    calc (fiber T).card = Fintype.card {π : Equiv.Perm (Fin N) // S.image π = T} := by
          simp [fiber, Fintype.card_subtype]
      _ = Fintype.card ({x // x ∈ S} ≃ {x // x ∈ T}) *
            Fintype.card ({x // x ∉ S} ≃ {x // x ∉ T}) := by
          rw [Fintype.card_congr e, Fintype.card_prod]
      _ = S.card.factorial * (N - S.card).factorial := by
          rw [Fintype.card_equiv (Fintype.equivOfCardEq heST),
              Fintype.card_equiv (Fintype.equivOfCardEq (hcompS.trans hcompT.symm)),
              Fintype.card_coe, hcompS]
  have hfilt_card : (Finset.univ.filter fun π : Equiv.Perm (Fin N) => ∀ x ∈ S, π x ∈ A).card =
      ((A.powersetCard S.card).biUnion fiber).card := congrArg Finset.card hfilt
  suffices hsuff : (((A.powersetCard S.card).biUnion fiber).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ) ≤ ((A.card : ℝ) / (N : ℝ)) ^ S.card by
    refine le_trans ?_ hsuff
    apply le_of_eq
    congr 2; convert hfilt_card
  rw [Finset.card_biUnion hdisj]
  have hsum : ∑ T ∈ A.powersetCard S.card, (fiber T).card =
      Nat.choose A.card S.card * (S.card.factorial * (N - S.card).factorial) := by
    rw [Finset.sum_congr rfl fun T hT => hfiber_card T
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hT).2⟩)]
    rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
  rw [hsum, Fintype.card_perm, Fintype.card_fin]
  have hsN : S.card ≤ N := by simpa using Finset.card_le_univ S
  have hfac := Nat.choose_mul_factorial_mul_factorial hsN
  have hNd : (N.factorial : ℝ) = (Nat.choose N S.card : ℝ) *
      ((S.card.factorial * (N - S.card).factorial : ℕ) : ℝ) := by
    exact_mod_cast (by rw [← hfac, mul_assoc])
  push_cast at hNd ⊢
  have hfp : (0 : ℝ) < (S.card.factorial : ℝ) * ((N - S.card).factorial : ℝ) := by
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hreq : ((Nat.choose A.card S.card : ℝ) *
        ((S.card.factorial : ℝ) * ((N - S.card).factorial : ℝ))) / (N.factorial : ℝ) =
      (Nat.choose A.card S.card : ℝ) / (Nat.choose N S.card : ℝ) := by
    rw [hNd]; field_simp
  rw [hreq]
  have hsub := P02_subset_into_target hN S.card hsN A
  have hfilt' : ((Finset.univ.powersetCard S.card).filter fun T : Finset (Fin N) => T ⊆ A) =
      A.powersetCard S.card := by ext T; simp [Finset.mem_powersetCard, and_comm]
  simpa [hfilt', Finset.card_powersetCard] using hsub

/-! ### Part 4: Chernoff lower tail for Bernoulli sums (for T04) -/

theorem bernoulli_card_inter_le_half_mean {X : Type*} [Fintype X] [DecidableEq X]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset X) :
    bernoulliProbability p (fun W => ((W ∩ S).card : ℝ) ≤ (S.card : ℝ) * p / 2) ≤
      Real.exp (-((S.card : ℝ) * p) / 8) := by
  let μ := bernoulliLaw (X := X) p hp0 hp1
  let m : ℝ := (S.card : ℝ) * p
  let f : Finset X → ℝ := fun W => Real.exp (-(Real.log 2) * ((W ∩ S).card : ℝ))
  have hf_nn : ∀ W, 0 ≤ f W := fun _ => (Real.exp_pos _).le
  have ht_pos : 0 < Real.exp (-(Real.log 2) * (m / 2)) := Real.exp_pos _
  have hmarkov : μ.prob (fun W => ((W ∩ S).card : ℝ) ≤ m / 2) ≤
      μ.expectation f / Real.exp (-(Real.log 2) * (m / 2)) := by
    calc μ.prob (fun W => ((W ∩ S).card : ℝ) ≤ m / 2)
        ≤ μ.prob (fun W => Real.exp (-(Real.log 2) * (m / 2)) ≤ f W) := by
          apply μ.prob_mono
          intro W hW
          apply Real.exp_le_exp.mpr
          have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          nlinarith
      _ ≤ μ.expectation f / Real.exp (-(Real.log 2) * (m / 2)) :=
          μ.prob_ge_le_expectation_div f hf_nn ht_pos
  have hf_prod : ∀ W, f W = ∏ x : X,
      if x ∈ S then (if decide (x ∈ W) then (1 / 2 : ℝ) else 1) else 1 := by
    intro W
    have hc : ((W ∩ S).card : ℝ) = ∑ x : X, if x ∈ S ∧ x ∈ W then (1 : ℝ) else 0 := by
      simp [Finset.sum_boole, Finset.inter_comm]
      congr 1; ext x; simp
    simp only [f, hc, Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro x _
    by_cases hxS : x ∈ S <;> by_cases hxW : x ∈ W <;> simp [hxS, hxW]
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hexp_f : μ.expectation f ≤ Real.exp (-m / 2) := by
    change bernoulliExpectation p f ≤ _
    rw [show f = (fun W => ∏ x : X,
        if x ∈ S then (if decide (x ∈ W) then (1 / 2 : ℝ) else 1) else 1) by funext W; exact hf_prod W]
    rw [bernoulliExpectation_product p (fun x b => if x ∈ S then (if b then (1 / 2 : ℝ) else 1) else 1)]
    calc ∏ x : X, (p * (if x ∈ S then (1 / 2 : ℝ) else 1) +
            (1 - p) * (if x ∈ S then (1 : ℝ) else 1))
        = ∏ x : X, (if x ∈ S then 1 - p / 2 else 1) := by
          apply Finset.prod_congr rfl
          intro x _
          by_cases hx : x ∈ S <;> simp [hx]; ring
      _ = (1 - p / 2) ^ S.card := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
          congr 2; ext x; simp
      _ ≤ (Real.exp (-(p / 2))) ^ S.card :=
          pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg (p / 2)) _
      _ = Real.exp (-m / 2) := by
          rw [← Real.exp_nat_mul]; congr 1; simp only [m]; ring
  have hlog2 : Real.log 2 ≤ 3 / 4 := by linarith [Real.log_two_lt_d9]
  have hm_nn : 0 ≤ m := mul_nonneg (Nat.cast_nonneg _) hp0
  calc bernoulliProbability p (fun W => ((W ∩ S).card : ℝ) ≤ m / 2)
      ≤ μ.expectation f / Real.exp (-(Real.log 2) * (m / 2)) := hmarkov
    _ ≤ Real.exp (-m / 2) / Real.exp (-(Real.log 2) * (m / 2)) :=
        div_le_div_of_nonneg_right hexp_f ht_pos.le
    _ = Real.exp (-m / 2 - -(Real.log 2) * (m / 2)) := (Real.exp_sub _ _).symm
    _ ≤ Real.exp (-m / 8) := Real.exp_le_exp.mpr (by nlinarith)

end

end JSP496
