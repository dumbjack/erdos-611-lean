module

public import JSP496.Hypergraph
public import JSP496.Probability
public import Mathlib.Tactic.Ring

@[expose] public section

/- T04: Fixed finite dense linear Berge-triangle-free `k`-uniform hypergraph.
   Matches `THRESHOLD.md` §"A fixed finite incidence structure" and
   `Blueprint/JSP496-T04-*.v0.md`. -/

namespace JSP496

open scoped BigOperators
open OAI.LeanBlast.SecondKahnKalai

attribute [local instance] Classical.propDecidable

private lemma choose_le_pow_base (a b : ℕ) : Nat.choose a b ≤ a ^ b := by
  have h1 : b.factorial * Nat.choose a b = a.descFactorial b :=
    (Nat.descFactorial_eq_factorial_mul_choose a b).symm
  have h2 : a.descFactorial b ≤ a ^ b := Nat.descFactorial_le_pow a b
  have h3 : 1 ≤ b.factorial := Nat.factorial_pos b
  nlinarith

private lemma choose_lower_half (a k : ℕ) (ha : 2 * k ≤ a) :
    ((a : ℝ) / 2) ^ k / (k.factorial : ℝ) ≤ (Nat.choose a k : ℝ) := by
  have hnat : a ^ k ≤ 2 ^ k * a.descFactorial k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := ih (by omega)
      rw [pow_succ, pow_succ, Nat.descFactorial_succ]
      have h2 : a ≤ 2 * (a - k) := by omega
      calc a ^ k * a ≤ (2 ^ k * a.descFactorial k) * (2 * (a - k)) := Nat.mul_le_mul h1 h2
        _ = 2 ^ k * 2 * ((a - k) * a.descFactorial k) := by ring
  have hreal : (a : ℝ) ^ k ≤ (2 : ℝ) ^ k * (a.descFactorial k : ℝ) := by exact_mod_cast hnat
  have hid : (Nat.choose a k : ℝ) * (k.factorial : ℝ) = (a.descFactorial k : ℝ) := by
    exact_mod_cast (by rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose])
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hfac_pos, hid, div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)]
  linarith

private lemma bernoulli_prob_pair {X : Type*} [Fintype X] [DecidableEq X]
    (p : ℝ) {a b : X} (hab : a ≠ b) :
    bernoulliProbability p (fun W => a ∈ W ∧ b ∈ W) = p ^ 2 := by
  have h := bernoulliProbability_subset (X := X) p ({a, b} : Finset X)
  have hc : ({a, b} : Finset X).card = 2 := by simp [hab]
  rw [hc] at h
  convert h using 1
  congr 1; funext W; simp [Finset.insert_subset_iff]

private lemma bernoulli_prob_triple {X : Type*} [Fintype X] [DecidableEq X]
    (p : ℝ) {a b c : X} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    bernoulliProbability p (fun W => a ∈ W ∧ b ∈ W ∧ c ∈ W) = p ^ 3 := by
  have h := bernoulliProbability_subset (X := X) p ({a, b, c} : Finset X)
  have hc : ({a, b, c} : Finset X).card = 3 := by simp [hab, hbc, hca.symm]
  rw [hc] at h
  convert h using 1
  congr 1; funext W; simp [Finset.insert_subset_iff]

private lemma finiteLaw_expectation_card_filter {Ω ι : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω) (S : Finset ι) (P : ι → Ω → Prop)
    [∀ ω, DecidablePred (fun i => P i ω)] :
    μ.expectation (fun ω => ((S.filter fun i => P i ω).card : ℝ)) =
      ∑ i ∈ S, μ.prob (P i) := by
  have h1 : ∀ ω, ((S.filter fun i => P i ω).card : ℝ) =
      ∑ i ∈ S, if P i ω then (1 : ℝ) else 0 := by
    intro ω; simp [Finset.sum_boole]
  calc μ.expectation (fun ω => ((S.filter fun i => P i ω).card : ℝ))
      = μ.expectation (fun ω => ∑ i ∈ S, if P i ω then (1 : ℝ) else 0) := by
          unfold FiniteLaw.expectation
          apply Finset.sum_congr rfl; intro ω _; congr 1
          exact (h1 ω).trans (by apply Finset.sum_congr rfl; intro i _; congr 1)
    _ = ∑ i ∈ S, μ.expectation (fun ω => if P i ω then (1 : ℝ) else 0) :=
          finiteLaw_expectation_sum_mem μ S _
    _ = ∑ i ∈ S, μ.prob (P i) := by
          apply Finset.sum_congr rfl; intro i _
          rw [FiniteLaw.prob_eq_expectation]
          unfold FiniteLaw.expectation
          apply Finset.sum_congr rfl; intro ω _; congr 1; dsimp only; congr 1

private lemma card_ksets_containing_pair (N k : ℕ) (hk : 2 ≤ k) {x y : Fin N} (hxy : x ≠ y) :
    (Finset.univ.filter fun e : {e : Finset (Fin N) // e.card = k} => x ∈ e.1 ∧ y ∈ e.1).card ≤
      N ^ (k - 2) := by
  have heq : (Finset.univ.filter fun e : {e : Finset (Fin N) // e.card = k} =>
        x ∈ e.1 ∧ y ∈ e.1).card =
      ((Finset.univ.powersetCard k).filter fun e : Finset (Fin N) =>
        ({x, y} : Finset (Fin N)) ⊆ e).card := by
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.insert_subset_iff, Finset.singleton_subset_iff] at he ⊢
      exact ⟨⟨Finset.subset_univ _, e.2⟩, he⟩
    · intro a _ b _ hab; exact Subtype.ext hab
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_powersetCard,
        Finset.insert_subset_iff, Finset.singleton_subset_iff] at he
      exact ⟨⟨e, he.1.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2⟩, rfl⟩
  rw [heq, card_powersetCard_filter_subset, Fintype.card_fin]
  have h2 : ({x, y} : Finset (Fin N)).card = 2 := by simp [hxy]
  rw [h2, ite_eq_left hk]
  exact (choose_le_pow_base (N - 2) (k - 2)).trans (Nat.pow_le_pow_left (Nat.sub_le N 2) _)

private lemma card_bad_pairs (N k : ℕ) (hk : 2 ≤ k) :
    ((Finset.univ : Finset ({e : Finset (Fin N) // e.card = k} ×
        {e : Finset (Fin N) // e.card = k})).filter fun q =>
      q.1 ≠ q.2 ∧ 2 ≤ (q.1.1 ∩ q.2.1).card).card ≤ N ^ (2 * (k - 1)) := by
  let X := {e : Finset (Fin N) // e.card = k}
  let edgeWith : Fin N → Fin N → Finset X :=
    fun x y => Finset.univ.filter fun e : X => x ∈ e.1 ∧ y ∈ e.1
  let box : Fin N × Fin N → Finset (X × X) := fun xy =>
    if xy.1 ≠ xy.2 then edgeWith xy.1 xy.2 ×ˢ edgeWith xy.1 xy.2 else ∅
  have hsub : ((Finset.univ : Finset (X × X)).filter fun q =>
      q.1 ≠ q.2 ∧ 2 ≤ (q.1.1 ∩ q.2.1).card) ⊆ Finset.univ.biUnion box := by
    intro ⟨a, b⟩ h
    have h2 : 2 ≤ (a.1 ∩ b.1).card := (Finset.mem_filter.mp h).2.2
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (a.1 ∩ b.1).card)
    simp only [Finset.mem_inter] at hx hy
    refine Finset.mem_biUnion.mpr ⟨(x, y), Finset.mem_univ _, ?_⟩
    dsimp only [box]
    rw [ite_eq_left hxy]
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1, hy.1⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2, hy.2⟩⟩
  calc _ ≤ (Finset.univ.biUnion box).card := Finset.card_le_card hsub
    _ ≤ ∑ xy : Fin N × Fin N, (box xy).card := Finset.card_biUnion_le
    _ ≤ ∑ _xy : Fin N × Fin N, N ^ (k - 2) * N ^ (k - 2) := by
        apply Finset.sum_le_sum
        intro ⟨x, y⟩ _
        dsimp only [box]
        by_cases hxy : x ≠ y
        · rw [ite_eq_left hxy, Finset.card_product]
          have hc := card_ksets_containing_pair N k hk hxy
          exact Nat.mul_le_mul hc hc
        · rw [ite_eq_right hxy, Finset.card_empty]; exact Nat.zero_le _
    _ = N ^ (2 * (k - 1)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          smul_eq_mul]
        rw [show N * N = N ^ 2 by ring, ← pow_add, ← pow_add]
        congr 1; omega

private lemma card_bad_tris (N k : ℕ) (hk : 2 ≤ k) :
    ((Finset.univ : Finset ({e : Finset (Fin N) // e.card = k} ×
        {e : Finset (Fin N) // e.card = k} ×
        {e : Finset (Fin N) // e.card = k})).filter fun t =>
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
      ∃ x y z : Fin N, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
        x ∈ t.1.1 ∧ y ∈ t.1.1 ∧ y ∈ t.2.1.1 ∧ z ∈ t.2.1.1 ∧
        z ∈ t.2.2.1 ∧ x ∈ t.2.2.1).card ≤ N ^ (3 * (k - 1)) := by
  let X := {e : Finset (Fin N) // e.card = k}
  let edgeWith : Fin N → Fin N → Finset X :=
    fun x y => Finset.univ.filter fun e : X => x ∈ e.1 ∧ y ∈ e.1
  let box : Fin N × Fin N × Fin N → Finset (X × X × X) := fun u =>
    if u.1 ≠ u.2.1 ∧ u.2.1 ≠ u.2.2 ∧ u.2.2 ≠ u.1 then
      edgeWith u.1 u.2.1 ×ˢ (edgeWith u.2.1 u.2.2 ×ˢ edgeWith u.2.2 u.1)
    else ∅
  let Tris : Finset (X × X × X) := Finset.univ.filter fun t =>
    t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
    ∃ x y z : Fin N, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
      x ∈ t.1.1 ∧ y ∈ t.1.1 ∧ y ∈ t.2.1.1 ∧ z ∈ t.2.1.1 ∧
      z ∈ t.2.2.1 ∧ x ∈ t.2.2.1
  change Tris.card ≤ _
  have hsub : Tris ⊆ Finset.univ.biUnion box := by
    intro ⟨a, b, c⟩ h
    obtain ⟨_, _, _, x, y, z, hxy, hyz, hzx, hxa, hya, hyb, hzb, hzc, hxc⟩ :=
      (Finset.mem_filter.mp h).2
    refine Finset.mem_biUnion.mpr ⟨(x, y, z), Finset.mem_univ _, ?_⟩
    dsimp only [box]
    rw [ite_eq_left ⟨hxy, hyz, hzx⟩]
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxa, hya⟩,
       Finset.mem_product.mpr
         ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyb, hzb⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzc, hxc⟩⟩⟩
  calc Tris.card ≤ (Finset.univ.biUnion box).card := Finset.card_le_card hsub
    _ ≤ ∑ u : Fin N × Fin N × Fin N, (box u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u : Fin N × Fin N × Fin N, N ^ (k - 2) * (N ^ (k - 2) * N ^ (k - 2)) := by
        apply Finset.sum_le_sum
        intro ⟨x, y, z⟩ _
        dsimp only [box]
        by_cases hxyz : x ≠ y ∧ y ≠ z ∧ z ≠ x
        · rw [ite_eq_left hxyz, Finset.card_product, Finset.card_product]
          exact Nat.mul_le_mul (card_ksets_containing_pair N k hk hxyz.1)
            (Nat.mul_le_mul (card_ksets_containing_pair N k hk hxyz.2.1)
              (card_ksets_containing_pair N k hk hxyz.2.2))
        · rw [ite_eq_right hxyz, Finset.card_empty]; exact Nat.zero_le _
    _ = N ^ (3 * (k - 1)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          smul_eq_mul]
        rw [show N * (N * N) = N ^ 3 by ring, ← pow_add, ← pow_add, ← pow_add]
        congr 1; omega

private lemma T04_incidence_of_large (N k : ℕ) (ρ D : ℝ)
    (hk : 2 ≤ k) (hρ0 : 0 < ρ)
    (hD : D = 32 * (k.factorial : ℝ) / (ρ / 4) ^ k)
    (hN1 : 1 ≤ N) (hND : D ≤ (N : ℝ))
    (hNρ : 4 * (k : ℝ) ≤ (N : ℝ) * ρ)
    (hNM : 3 * (D ^ 2 + D ^ 3) + 1 ≤ (N : ℝ)) :
    ∃ E : Finset (Finset (Fin N)), IncidenceGood N k ρ E := by
  have hDpos : 0 < D := by rw [hD]; positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hNpow_ge : (N : ℝ) ≤ (N : ℝ) ^ (k - 1) := by
    calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (N : ℝ) ^ (k - 1) := pow_le_pow_right₀ (by exact_mod_cast hN1) (by omega)
  let p : ℝ := D / (N : ℝ) ^ (k - 1)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one (by positivity)).mpr (hND.trans hNpow_ge)
  let X := {e : Finset (Fin N) // e.card = k}
  let μ : FiniteLaw (Finset X) := bernoulliLaw p hp0 hp1
  let Pairs : Finset (X × X) := Finset.univ.filter fun q =>
    q.1 ≠ q.2 ∧ 2 ≤ (q.1.1 ∩ q.2.1).card
  let Tris : Finset (X × X × X) := Finset.univ.filter fun t =>
    t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
    ∃ x y z : Fin N, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
      x ∈ t.1.1 ∧ y ∈ t.1.1 ∧ y ∈ t.2.1.1 ∧ z ∈ t.2.1.1 ∧ z ∈ t.2.2.1 ∧ x ∈ t.2.2.1
  let DenseU : Finset (Finset (Fin N)) := Finset.univ.filter fun U =>
    ρ * (N : ℝ) / 2 ≤ (U.card : ℝ)
  let inU : Finset (Fin N) → Finset X := fun U => Finset.univ.filter fun e : X => e.1 ⊆ U
  let BadDense : Finset X → Prop := fun W =>
    ∃ U ∈ DenseU, (W ∩ inU U).card < 16 * N
  let fPairs : Finset X → ℝ := fun W => ((Pairs.filter fun q => q.1 ∈ W ∧ q.2 ∈ W).card : ℝ)
  let fTris : Finset X → ℝ := fun W =>
    ((Tris.filter fun t => t.1 ∈ W ∧ t.2.1 ∈ W ∧ t.2.2 ∈ W).card : ℝ)
  let badCount : Finset X → ℝ := fun W => fPairs W + fTris W
  have hBadDense : μ.prob BadDense ≤ 2 / 5 := by
    have heach : ∀ U ∈ DenseU,
        μ.prob (fun W => (W ∩ inU U).card < 16 * N) ≤ Real.exp (-4 * (N : ℝ)) := by
      intro U hU
      have hUge : ρ * (N : ℝ) / 2 ≤ (U.card : ℝ) := (Finset.mem_filter.mp hU).2
      have hU2k_r : 2 * (k : ℝ) ≤ (U.card : ℝ) := by linarith
      have hU2k : 2 * k ≤ U.card := by exact_mod_cast hU2k_r
      have hinU_card : (inU U).card = Nat.choose U.card k := by
        rw [← Finset.card_powersetCard]
        refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
        · intro e he
          exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp he).2, e.2⟩
        · intro a _ b _ hab; exact Subtype.ext hab
        · intro e he
          have he' := Finset.mem_powersetCard.mp he
          exact ⟨⟨e, he'.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.1⟩, rfl⟩
      have hmean : 32 * (N : ℝ) ≤ ((inU U).card : ℝ) * p := by
        rw [hinU_card]
        have hch : (ρ / 4) ^ k * (N : ℝ) ^ k / (k.factorial : ℝ) ≤ (Nat.choose U.card k : ℝ) := by
          have h1 := choose_lower_half U.card k hU2k
          have h2 : (ρ / 4) * (N : ℝ) ≤ (U.card : ℝ) / 2 := by linarith
          calc (ρ / 4) ^ k * (N : ℝ) ^ k / (k.factorial : ℝ)
              = ((ρ / 4) * (N : ℝ)) ^ k / (k.factorial : ℝ) := by rw [mul_pow]
            _ ≤ ((U.card : ℝ) / 2) ^ k / (k.factorial : ℝ) :=
                div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 k) (by positivity)
            _ ≤ (Nat.choose U.card k : ℝ) := h1
        have hNk : (N : ℝ) ^ k = (N : ℝ) ^ (k - 1) * (N : ℝ) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        have heq : ((ρ / 4) ^ k * (N : ℝ) ^ k / (k.factorial : ℝ)) * p = 32 * (N : ℝ) := by
          simp only [p, hD, hNk]
          have hfne : (k.factorial : ℝ) ≠ 0 := by positivity
          have hrne : (ρ / 4) ^ k ≠ 0 := by positivity
          have hNne : (N : ℝ) ^ (k - 1) ≠ 0 := by positivity
          field_simp
        exact heq ▸ mul_le_mul_of_nonneg_right hch hp0
      have hch_tail := bernoulli_card_inter_le_half_mean (X := X) hp0 hp1 (inU U)
      calc μ.prob (fun W => (W ∩ inU U).card < 16 * N)
          ≤ bernoulliProbability p (fun W =>
              ((W ∩ inU U).card : ℝ) ≤ ((inU U).card : ℝ) * p / 2) := by
            apply μ.prob_mono
            intro W hW
            have hW' : ((W ∩ inU U).card : ℝ) < 16 * (N : ℝ) := by exact_mod_cast hW
            linarith
        _ ≤ Real.exp (-(((inU U).card : ℝ) * p) / 8) := hch_tail
        _ ≤ Real.exp (-4 * (N : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    have hDenseCard : DenseU.card ≤ 2 ^ N := by
      calc DenseU.card ≤ (Finset.univ : Finset (Finset (Fin N))).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = 2 ^ N := by simp
    have hbase : (2 : ℝ) * Real.exp (-4) ≤ 2 / 5 := by
      have he4 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
      rw [Real.exp_neg, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) he4
    calc μ.prob BadDense
        ≤ ∑ U ∈ DenseU, μ.prob (fun W => (W ∩ inU U).card < 16 * N) :=
          finiteLaw_prob_exists_mem_le μ DenseU _
      _ ≤ ∑ _U ∈ DenseU, Real.exp (-4 * (N : ℝ)) := Finset.sum_le_sum heach
      _ = (DenseU.card : ℝ) * Real.exp (-4 * (N : ℝ)) := by simp [nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ N * Real.exp (-4 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hDenseCard) (Real.exp_pos _).le
      _ = ((2 : ℝ) * Real.exp (-4)) ^ N := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      _ ≤ (2 / 5 : ℝ) ^ N := pow_le_pow_left₀ (by positivity) hbase N
      _ ≤ (2 / 5 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hN1
      _ = 2 / 5 := pow_one _
  have hExpPairs : μ.expectation fPairs ≤ D ^ 2 := by
    have hlin := finiteLaw_expectation_card_filter μ Pairs (fun q W => q.1 ∈ W ∧ q.2 ∈ W)
    have hPairs_card : Pairs.card ≤ N ^ (2 * (k - 1)) := by
      convert card_bad_pairs N k hk
    calc μ.expectation fPairs
        = ∑ q ∈ Pairs, μ.prob (fun W => q.1 ∈ W ∧ q.2 ∈ W) := by convert hlin
      _ = ∑ _q ∈ Pairs, p ^ 2 := by
          apply Finset.sum_congr rfl
          intro q hq
          exact bernoulli_prob_pair p (Finset.mem_filter.mp hq).2.1
      _ = (Pairs.card : ℝ) * p ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ ((N ^ (2 * (k - 1)) : ℕ) : ℝ) * p ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hPairs_card) (by positivity)
      _ = D ^ 2 := by
          simp only [p, Nat.cast_pow, div_pow, ← pow_mul, mul_comm 2 (k - 1)]
          have hne : (N : ℝ) ^ ((k - 1) * 2) ≠ 0 := by positivity
          field_simp
  have hExpTris : μ.expectation fTris ≤ D ^ 3 := by
    have hlin := finiteLaw_expectation_card_filter μ Tris
      (fun t W => t.1 ∈ W ∧ t.2.1 ∈ W ∧ t.2.2 ∈ W)
    have hTris_card : Tris.card ≤ N ^ (3 * (k - 1)) := by
      convert card_bad_tris N k hk
    calc μ.expectation fTris
        = ∑ t ∈ Tris, μ.prob (fun W => t.1 ∈ W ∧ t.2.1 ∈ W ∧ t.2.2 ∈ W) := by convert hlin
      _ = ∑ _t ∈ Tris, p ^ 3 := by
          apply Finset.sum_congr rfl
          intro t ht
          have h := (Finset.mem_filter.mp ht).2
          exact bernoulli_prob_triple p h.1 h.2.1 h.2.2.1
      _ = (Tris.card : ℝ) * p ^ 3 := by simp [nsmul_eq_mul]
      _ ≤ ((N ^ (3 * (k - 1)) : ℕ) : ℝ) * p ^ 3 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hTris_card) (by positivity)
      _ = D ^ 3 := by
          simp only [p, Nat.cast_pow, div_pow, ← pow_mul, mul_comm 3 (k - 1)]
          have hne : (N : ℝ) ^ ((k - 1) * 3) ≠ 0 := by positivity
          field_simp
  have hBadCount : μ.prob (fun W => (N : ℝ) ≤ badCount W) ≤ 1 / 2 := by
    have hnn : ∀ W, 0 ≤ badCount W := fun _ => by positivity
    have hexp : μ.expectation badCount ≤ D ^ 2 + D ^ 3 := by
      have hadd := μ.expectation_add fPairs fTris
      change μ.expectation (fun W => fPairs W + fTris W) ≤ _
      rw [hadd]
      linarith
    calc μ.prob (fun W => (N : ℝ) ≤ badCount W)
        ≤ μ.expectation badCount / (N : ℝ) := μ.prob_ge_le_expectation_div badCount hnn hNpos
      _ ≤ (D ^ 2 + D ^ 3) / (N : ℝ) := div_le_div_of_nonneg_right hexp hNpos.le
      _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hNpos (by norm_num)]; linarith
  have hlt : μ.prob (fun W => BadDense W ∨ (N : ℝ) ≤ badCount W) < 1 := by
    calc μ.prob (fun W => BadDense W ∨ (N : ℝ) ≤ badCount W)
        ≤ μ.prob BadDense + μ.prob (fun W => (N : ℝ) ≤ badCount W) := μ.prob_union_le _ _
      _ ≤ 2 / 5 + 1 / 2 := add_le_add hBadDense hBadCount
      _ < 1 := by norm_num
  obtain ⟨W, hW⟩ := finiteLaw_exists_not_of_prob_lt_one μ hlt
  push Not at hW
  rcases hW with ⟨hWdense, hWcnt⟩
  let PairsW := Pairs.filter fun q => q.1 ∈ W ∧ q.2 ∈ W
  let TrisW := Tris.filter fun t => t.1 ∈ W ∧ t.2.1 ∈ W ∧ t.2.2 ∈ W
  let Del : Finset X := PairsW.image Prod.fst ∪ TrisW.image Prod.fst
  have hDel_card : Del.card ≤ N := by
    have hsum_r : ((PairsW.card + TrisW.card : ℕ) : ℝ) < (N : ℝ) := by
      push_cast; exact hWcnt
    have hsum_lt : PairsW.card + TrisW.card < N := by exact_mod_cast hsum_r
    calc Del.card ≤ (PairsW.image Prod.fst).card + (TrisW.image Prod.fst).card :=
          Finset.card_union_le _ _
      _ ≤ PairsW.card + TrisW.card := add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ N := hsum_lt.le
  let W' : Finset X := W \ Del
  let E : Finset (Finset (Fin N)) := W'.image Subtype.val
  refine ⟨E, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
    exact a.2
  · intro e he f hf hef
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hf
    have hab : a ≠ b := fun h => hef (congrArg Subtype.val h)
    by_contra h2
    have hmem : (a, b) ∈ PairsW := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, by dsimp only; omega⟩,
       (Finset.mem_sdiff.mp ha).1, (Finset.mem_sdiff.mp hb).1⟩
    exact (Finset.mem_sdiff.mp ha).2
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(a, b), hmem, rfl⟩))
  · rintro ⟨e, he, f, hf, g, hg, hef, hfg, hge, x, y, z, hxy, hyz, hzx,
      hxe, hye, hyf, hzf, hzg, hxg⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hg
    have hab : a ≠ b := fun h => hef (congrArg Subtype.val h)
    have hbc : b ≠ c := fun h => hfg (congrArg Subtype.val h)
    have hca : c ≠ a := fun h => hge (congrArg Subtype.val h)
    have hmem : (a, b, c) ∈ TrisW := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hbc, hca,
         x, y, z, hxy, hyz, hzx, hxe, hye, hyf, hzf, hzg, hxg⟩,
       (Finset.mem_sdiff.mp ha).1, (Finset.mem_sdiff.mp hb).1, (Finset.mem_sdiff.mp hc).1⟩
    exact (Finset.mem_sdiff.mp ha).2
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, b, c), hmem, rfl⟩))
  · intro U hU
    have hUmem : U ∈ DenseU := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩
    have h16 : 16 * N ≤ (W ∩ inU U).card := by
      by_contra hlt16
      exact hWdense ⟨U, hUmem, by omega⟩
    have hsub : W ∩ inU U ⊆ (W'.filter fun a => a.1 ⊆ U) ∪ Del := by
      intro a ha
      by_cases had : a ∈ Del
      · exact Finset.mem_union_right _ had
      · simp only [Finset.mem_inter, inU, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha.1, had⟩, ha.2⟩)
    have hW'c : 15 * N ≤ (W'.filter fun a => a.1 ⊆ U).card := by
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    have heq : (E.filter fun e => e ⊆ U).card = (W'.filter fun a => a.1 ⊆ U).card := by
      symm
      refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_filter] at ha ⊢
        exact ⟨Finset.mem_image_of_mem Subtype.val ha.1, ha.2⟩
      · intro a _ b _ hab; exact Subtype.ext hab
      · intro e he
        simp only [Finset.mem_filter, E, Finset.mem_image] at he
        obtain ⟨⟨a, ha, rfl⟩, haU⟩ := he
        exact ⟨a, Finset.mem_filter.mpr ⟨ha, haU⟩, rfl⟩
    omega

/-- T04: For every `k ≥ 2` and `0 < ρ < 1`, there exists a finite `N > 0` and a
    `k`-uniform hypergraph `E` on `Fin N` satisfying `IncidenceGood N k ρ E`. -/
theorem T04_incidence (k : ℕ) (ρ : ℝ) (hk : 2 ≤ k) (hρ0 : 0 < ρ) (_hρ1 : ρ < 1) :
    ∃ (N : ℕ) (E : Finset (Finset (Fin N))), 0 < N ∧ IncidenceGood N k ρ E := by
  let D : ℝ := 32 * (k.factorial : ℝ) / (ρ / 4) ^ k
  let N : ℕ := max 1 (max ⌈D⌉₊ (max ⌈4 * (k : ℝ) / ρ⌉₊ ⌈3 * (D ^ 2 + D ^ 3) + 1⌉₊))
  have hN1 : 1 ≤ N := le_max_left _ _
  have hND : D ≤ (N : ℝ) := (Nat.le_ceil D).trans
    (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _)))
  have hNρ : 4 * (k : ℝ) ≤ (N : ℝ) * ρ := (div_le_iff₀ hρ0).mp <|
    (Nat.le_ceil _).trans (Nat.cast_le.mpr
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hNM : 3 * (D ^ 2 + D ^ 3) + 1 ≤ (N : ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  obtain ⟨E, hE⟩ := T04_incidence_of_large N k ρ D hk hρ0 rfl hN1 hND hNρ hNM
  exact ⟨N, E, hN1, hE⟩

end JSP496
