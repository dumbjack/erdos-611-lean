module

public import JSP496.Probability
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/- S02: Robust Hall slot lists via probabilistic method (without-replacement counting).
   Matches `Blueprint/LeafContracts.v0.lean` (`RobustHall` and `S02_hall_exists`). -/

namespace JSP496

open scoped BigOperators
open OAI.LeanBlast.SecondKahnKalai

attribute [local instance] Classical.propDecidable

/-- Robust Hall property: each of `r` nodes gets `16` distinct slots in `Fin K`,
    and for any `≤ cap` nodes, retaining at least `8` arbitrary slots per node
    still admits an injective system of distinct representatives. -/
def RobustHall (r K cap : ℕ) (L : Fin r → Finset (Fin K)) : Prop :=
  (∀ i, (L i).card = 16) ∧
  ∀ A : Finset (Fin r), A.card ≤ cap →
    ∀ P : Fin r → Finset (Fin K),
      (∀ i ∈ A, P i ⊆ L i ∧ 8 ≤ (P i).card) →
      ∃ f : Fin r → Fin K,
        (∀ i ∈ A, f i ∈ P i) ∧
        (∀ i ∈ A, ∀ j ∈ A, f i = f j → i = j)

/-- Exact identity relating choosing an `8`-subset inside `U` and completing to `16`
    to `choose 16 8 * descFactorial`. -/
private lemma choose_eight_mul_compl_div (K t : ℕ) (hK : 16 ≤ K) :
    ((Nat.choose t 8 * Nat.choose (K - 8) 8 : ℕ) : ℝ) / (Nat.choose K 16 : ℝ) =
      (Nat.choose 16 8 : ℝ) * ((t.descFactorial 8 : ℝ) / (K.descFactorial 8 : ℝ)) := by
  have hK16_pos : (0 : ℝ) < (Nat.choose K 16 : ℝ) := by exact_mod_cast Nat.choose_pos hK
  have hKd_pos : (0 : ℝ) < (K.descFactorial 8 : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega : 8 ≤ K)
  have hK8d : K.descFactorial 16 = K.descFactorial 8 * (K - 8).descFactorial 8 := by
    have h1 : K.descFactorial 16 * (K - 16).factorial = K.factorial := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (Nat.factorial 16)]
      exact Nat.choose_mul_factorial_mul_factorial hK
    have h2 : K.descFactorial 8 * (K - 8).factorial = K.factorial := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (Nat.factorial 8)]
      exact Nat.choose_mul_factorial_mul_factorial (by omega : 8 ≤ K)
    have h3 : (K - 8).descFactorial 8 * (K - 16).factorial = (K - 8).factorial := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (Nat.factorial 8)]
      have := Nat.choose_mul_factorial_mul_factorial (show 8 ≤ K - 8 by omega)
      rwa [show K - 8 - 8 = K - 16 by omega] at this
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (K - 16))
    rw [h1, mul_assoc, h3, h2]
  let f8 := Nat.factorial 8
  let f16 := Nat.factorial 16
  have ht8 : f8 * Nat.choose t 8 = t.descFactorial 8 :=
    (Nat.descFactorial_eq_factorial_mul_choose t 8).symm
  have hK8c : f8 * Nat.choose (K - 8) 8 = (K - 8).descFactorial 8 :=
    (Nat.descFactorial_eq_factorial_mul_choose (K - 8) 8).symm
  have hK16c : f16 * Nat.choose K 16 = K.descFactorial 16 :=
    (Nat.descFactorial_eq_factorial_mul_choose K 16).symm
  have h16c : Nat.choose 16 8 * f8 * f8 = f16 := by
    simpa [f8, f16] using Nat.choose_mul_factorial_mul_factorial (show 8 ≤ 16 by decide)
  have hnat : Nat.choose t 8 * Nat.choose (K - 8) 8 * K.descFactorial 8 * (f8 * f8) =
      Nat.choose 16 8 * t.descFactorial 8 * Nat.choose K 16 * (f8 * f8) := by
    calc Nat.choose t 8 * Nat.choose (K - 8) 8 * K.descFactorial 8 * (f8 * f8)
        = (f8 * Nat.choose t 8) * (f8 * Nat.choose (K - 8) 8) * K.descFactorial 8 := by ring
      _ = t.descFactorial 8 * (K - 8).descFactorial 8 * K.descFactorial 8 := by rw [ht8, hK8c]
      _ = t.descFactorial 8 * K.descFactorial 16 := by rw [hK8d]; ring
      _ = t.descFactorial 8 * (f16 * Nat.choose K 16) := by rw [hK16c]
      _ = t.descFactorial 8 * ((Nat.choose 16 8 * f8 * f8) * Nat.choose K 16) := by rw [h16c]
      _ = Nat.choose 16 8 * t.descFactorial 8 * Nat.choose K 16 * (f8 * f8) := by ring
  have hnat' : Nat.choose t 8 * Nat.choose (K - 8) 8 * K.descFactorial 8 =
      Nat.choose 16 8 * t.descFactorial 8 * Nat.choose K 16 :=
    Nat.eq_of_mul_eq_mul_right (by positivity) hnat
  rw [mul_div_assoc', div_eq_div_iff hK16_pos.ne' hKd_pos.ne']
  exact_mod_cast hnat'

/-- For a uniform `16`-subset `T` of `Fin K` and fixed `U` of size `t`,
    `P(|T ∩ U| ≥ 8) ≤ 2^16 * (t / K)^8`. -/
private lemma prob_inter_ge_eight {K : ℕ} (hK : 16 ≤ K)
    [Nonempty {T : Finset (Fin K) // T.card = 16}]
    (U : Finset (Fin K)) :
    (FiniteLaw.uniform {T : Finset (Fin K) // T.card = 16}).prob
      (fun T => 8 ≤ (T.1 ∩ U).card) ≤
      (2 : ℝ) ^ 16 * ((U.card : ℝ) / (K : ℝ)) ^ 8 := by
  rw [FiniteLaw.uniform_prob]
  let P16 : Finset (Finset (Fin K)) := Finset.univ.powersetCard 16
  have hcard_univ : Fintype.card {T : Finset (Fin K) // T.card = 16} = Nat.choose K 16 := by
    have h1 : Fintype.card {T : Finset (Fin K) // T.card = 16} = P16.card := by
      rw [Fintype.card_of_subtype P16]
      intro T; simp [P16, Finset.mem_powersetCard]
    rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hcard_bad : (Finset.univ.filter fun T : {T : Finset (Fin K) // T.card = 16} =>
        8 ≤ (T.1 ∩ U).card).card =
      (P16.filter fun T => 8 ≤ (T ∩ U).card).card := by
    refine Finset.card_bij (fun T _ => T.1) ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P16, Finset.mem_powersetCard] at hT ⊢
      exact ⟨⟨Finset.subset_univ _, T.2⟩, hT⟩
    · intro a _ b _ hab; exact Subtype.ext hab
    · intro T hT
      simp only [Finset.mem_filter, P16, Finset.mem_powersetCard] at hT
      exact ⟨⟨T, hT.1.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT.2⟩, rfl⟩
  have hsub : (P16.filter fun T => 8 ≤ (T ∩ U).card) ⊆
      (U.powersetCard 8).biUnion (fun Q => P16.filter fun T => Q ⊆ T) := by
    intro T hT
    simp only [Finset.mem_filter] at hT
    obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq hT.2
    refine Finset.mem_biUnion.mpr ⟨Q, ?_, ?_⟩
    · exact Finset.mem_powersetCard.mpr ⟨hQsub.trans Finset.inter_subset_right, hQcard⟩
    · exact Finset.mem_filter.mpr ⟨hT.1, hQsub.trans Finset.inter_subset_left⟩
  have hcount : (P16.filter fun T => 8 ≤ (T ∩ U).card).card ≤
      Nat.choose U.card 8 * Nat.choose (K - 8) 8 := by
    calc (P16.filter fun T => 8 ≤ (T ∩ U).card).card
        ≤ ((U.powersetCard 8).biUnion (fun Q => P16.filter fun T => Q ⊆ T)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ Q ∈ U.powersetCard 8, (P16.filter fun T => Q ⊆ T).card := Finset.card_biUnion_le
      _ = ∑ _Q ∈ U.powersetCard 8, Nat.choose (K - 8) 8 := by
          apply Finset.sum_congr rfl
          intro Q hQ
          have hQc : Q.card = 8 := (Finset.mem_powersetCard.mp hQ).2
          have := card_powersetCard_filter_subset 16 Q
          simpa [P16, hQc, Fintype.card_fin] using this
      _ = Nat.choose U.card 8 * Nat.choose (K - 8) 8 := by
          rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
  have hpos : (0 : ℝ) < (Nat.choose K 16 : ℝ) := by exact_mod_cast Nat.choose_pos hK
  rw [hcard_univ]
  suffices hs : ((P16.filter fun T => 8 ≤ (T ∩ U).card).card : ℝ) / (Nat.choose K 16 : ℝ) ≤
      (2 : ℝ) ^ 16 * ((U.card : ℝ) / (K : ℝ)) ^ 8 by
    exact le_trans (le_of_eq (by congr 2; convert hcard_bad)) hs
  calc ((P16.filter fun T => 8 ≤ (T ∩ U).card).card : ℝ) / (Nat.choose K 16 : ℝ)
      ≤ ((Nat.choose U.card 8 * Nat.choose (K - 8) 8 : ℕ) : ℝ) / (Nat.choose K 16 : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcount) hpos.le
    _ = (Nat.choose 16 8 : ℝ) * ((U.card.descFactorial 8 : ℝ) / (K.descFactorial 8 : ℝ)) :=
        choose_eight_mul_compl_div K U.card hK
    _ ≤ (2 : ℝ) ^ 16 * ((U.card : ℝ) / (K : ℝ)) ^ 8 := by
        apply mul_le_mul (choose_le_two_pow 16 8)
          (descFactorial_div_le_pow U.card K 8 (by simpa using Finset.card_le_univ U) (by omega))
          (by positivity) (by positivity)

private lemma sum_quarter_pow_le (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / 4 : ℝ) ^ (k + 1) ≤ (1 / 3 : ℝ) := by
  suffices h : ∑ k ∈ Finset.range n, (1 / 4 : ℝ) ^ (k + 1) = (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ n) by
    rw [h]
    have : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ n := by positivity
    linarith
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]; ring

/-- S02: Existence of robust Hall slot lists at a single level. -/
theorem S02_hall_exists (r K cap : ℕ)
    (hK : 16 ≤ K) (hcap : cap < K)
    (hsmall : (Real.exp 2) * 2 ^ 16 * (r : ℝ) / (K : ℝ) *
       ((cap : ℝ) / (K : ℝ)) ^ 6 ≤ (1 / 4 : ℝ)) :
    ∃ L : Fin r → Finset (Fin K), RobustHall r K cap L := by
  let Ω1 := {T : Finset (Fin K) // T.card = 16}
  obtain ⟨T₀, _, hT₀c⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin K))) (by simpa using hK)
  have : Nonempty Ω1 := ⟨⟨T₀, hT₀c⟩⟩
  let μ1 : FiniteLaw Ω1 := FiniteLaw.uniform Ω1
  let μ : FiniteLaw (Fin r → Ω1) := FiniteLaw.pi (fun _ => μ1)
  let Bad : (Fin r → Ω1) → Prop := fun L =>
    ∃ t ∈ Finset.range cap,
      ∃ B ∈ (Finset.univ : Finset (Fin r)).powersetCard (t + 1),
        ∃ U ∈ (Finset.univ : Finset (Fin K)).powersetCard (t + 1),
          ∀ i ∈ B, 8 ≤ ((L i).1 ∩ U).card
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hBad_t : ∀ t ∈ Finset.range cap,
      μ.prob (fun L =>
        ∃ B ∈ (Finset.univ : Finset (Fin r)).powersetCard (t + 1),
          ∃ U ∈ (Finset.univ : Finset (Fin K)).powersetCard (t + 1),
            ∀ i ∈ B, 8 ≤ ((L i).1 ∩ U).card) ≤ (1 / 4 : ℝ) ^ (t + 1) := by
    intro t ht
    have htcap : t + 1 ≤ cap := Nat.succ_le_of_lt (Finset.mem_range.mp ht)
    have htpos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
    let p_single : ℝ := (2 : ℝ) ^ 16 * (((t + 1 : ℕ) : ℝ) / (K : ℝ)) ^ 8
    have hstep1 : μ.prob (fun L =>
        ∃ B ∈ (Finset.univ : Finset (Fin r)).powersetCard (t + 1),
          ∃ U ∈ (Finset.univ : Finset (Fin K)).powersetCard (t + 1),
            ∀ i ∈ B, 8 ≤ ((L i).1 ∩ U).card) ≤
        ∑ B ∈ (Finset.univ : Finset (Fin r)).powersetCard (t + 1),
          ∑ U ∈ (Finset.univ : Finset (Fin K)).powersetCard (t + 1),
            μ.prob (fun L => ∀ i ∈ B, 8 ≤ ((L i).1 ∩ U).card) := by
      refine (finiteLaw_prob_exists_mem_le μ _ _).trans ?_
      exact Finset.sum_le_sum fun B _ => finiteLaw_prob_exists_mem_le μ _ _
    have hpair : ∀ B ∈ (Finset.univ : Finset (Fin r)).powersetCard (t + 1),
        ∀ U ∈ (Finset.univ : Finset (Fin K)).powersetCard (t + 1),
          μ.prob (fun L => ∀ i ∈ B, 8 ≤ ((L i).1 ∩ U).card) ≤ p_single ^ (t + 1) := by
      intro B hB U hU
      have hBc : B.card = t + 1 := (Finset.mem_powersetCard.mp hB).2
      have hUc : U.card = t + 1 := (Finset.mem_powersetCard.mp hU).2
      have hpi := finiteLaw_pi_prob_forall_mem (fun _ : Fin r => μ1) B
        (fun _ T => 8 ≤ (T.1 ∩ U).card)
      refine (le_of_eq (by convert hpi)).trans ?_
      calc ∏ _i ∈ B, μ1.prob (fun T => 8 ≤ (T.1 ∩ U).card)
          = (μ1.prob (fun T => 8 ≤ (T.1 ∩ U).card)) ^ B.card := Finset.prod_const _
        _ ≤ p_single ^ B.card := pow_le_pow_left₀ (μ1.prob_nonneg _)
            (by simpa [p_single, hUc] using prob_inter_ge_eight hK U) _
        _ = ∏ _i ∈ B, p_single := (Finset.prod_const _).symm
        _ = p_single ^ (t + 1) := by rw [Finset.prod_const, hBc]
    have hsum : ∑ B ∈ (Finset.univ : Finset (Fin r)).powersetCard (t + 1),
          ∑ U ∈ (Finset.univ : Finset (Fin K)).powersetCard (t + 1),
            μ.prob (fun L => ∀ i ∈ B, 8 ≤ ((L i).1 ∩ U).card) ≤
        (Nat.choose r (t + 1) : ℝ) * (Nat.choose K (t + 1) : ℝ) * p_single ^ (t + 1) := by
      calc _ ≤ ∑ _B ∈ (Finset.univ : Finset (Fin r)).powersetCard (t + 1),
                ∑ _U ∈ (Finset.univ : Finset (Fin K)).powersetCard (t + 1),
                  p_single ^ (t + 1) :=
            Finset.sum_le_sum fun B hB => Finset.sum_le_sum fun U hU => hpair B hB U hU
        _ = (Nat.choose r (t + 1) : ℝ) * (Nat.choose K (t + 1) : ℝ) * p_single ^ (t + 1) := by
            simp [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_assoc]
    have hch1 := choose_le_exp_pow r (t + 1) (Nat.succ_pos t)
    have hch2 := choose_le_exp_pow K (t + 1) (Nat.succ_pos t)
    have hbase : (Real.exp 1 * (r : ℝ) / ((t + 1 : ℕ) : ℝ)) *
          (Real.exp 1 * (K : ℝ) / ((t + 1 : ℕ) : ℝ)) * p_single ≤ 1 / 4 := by
      have heq : (Real.exp 1 * (r : ℝ) / ((t + 1 : ℕ) : ℝ)) *
            (Real.exp 1 * (K : ℝ) / ((t + 1 : ℕ) : ℝ)) * p_single =
          (Real.exp 2) * 2 ^ 16 * (r : ℝ) / (K : ℝ) *
            (((t + 1 : ℕ) : ℝ) / (K : ℝ)) ^ 6 := by
        have hexp2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by
          rw [← Real.exp_add]; norm_num
        simp only [p_single]
        field_simp
        rw [← hexp2]; ring
      rw [heq]
      have htle : (((t + 1 : ℕ) : ℝ) / (K : ℝ)) ≤ ((cap : ℝ) / (K : ℝ)) :=
        div_le_div_of_nonneg_right (by exact_mod_cast htcap) hKpos.le
      calc (Real.exp 2) * 2 ^ 16 * (r : ℝ) / (K : ℝ) *
              (((t + 1 : ℕ) : ℝ) / (K : ℝ)) ^ 6
          ≤ (Real.exp 2) * 2 ^ 16 * (r : ℝ) / (K : ℝ) *
              ((cap : ℝ) / (K : ℝ)) ^ 6 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) htle 6) (by positivity)
        _ ≤ 1 / 4 := hsmall
    calc μ.prob _ ≤ (Nat.choose r (t + 1) : ℝ) * (Nat.choose K (t + 1) : ℝ) * p_single ^ (t + 1) :=
          hstep1.trans hsum
      _ ≤ (Real.exp 1 * (r : ℝ) / ((t + 1 : ℕ) : ℝ)) ^ (t + 1) *
            (Real.exp 1 * (K : ℝ) / ((t + 1 : ℕ) : ℝ)) ^ (t + 1) * p_single ^ (t + 1) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul hch1 hch2 (by positivity) (by positivity)
      _ = ((Real.exp 1 * (r : ℝ) / ((t + 1 : ℕ) : ℝ)) *
            (Real.exp 1 * (K : ℝ) / ((t + 1 : ℕ) : ℝ)) * p_single) ^ (t + 1) := by
          rw [← mul_pow, ← mul_pow]
      _ ≤ (1 / 4 : ℝ) ^ (t + 1) := pow_le_pow_left₀ (by positivity) hbase (t + 1)
  have hlt : μ.prob Bad < 1 := by
    calc μ.prob Bad
        ≤ ∑ t ∈ Finset.range cap, μ.prob (fun L =>
            ∃ B ∈ (Finset.univ : Finset (Fin r)).powersetCard (t + 1),
              ∃ U ∈ (Finset.univ : Finset (Fin K)).powersetCard (t + 1),
                ∀ i ∈ B, 8 ≤ ((L i).1 ∩ U).card) := finiteLaw_prob_exists_mem_le μ _ _
      _ ≤ ∑ t ∈ Finset.range cap, (1 / 4 : ℝ) ^ (t + 1) := Finset.sum_le_sum hBad_t
      _ ≤ 1 / 3 := sum_quarter_pow_le cap
      _ < 1 := by norm_num
  obtain ⟨L, hL⟩ := finiteLaw_exists_not_of_prob_lt_one μ hlt
  refine ⟨fun i => (L i).1, fun i => (L i).2, ?_⟩
  intro A hAcap P hP
  have hhall : ∀ B ⊆ A, B.card ≤ (B.biUnion P).card := by
    intro B hBA
    by_contra hB
    push Not at hB
    have hBne : 1 ≤ B.card := by omega
    have hBAc : B.card ≤ A.card := Finset.card_le_card hBA
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : B.card ≠ 0)
    have htcap : t < cap := by omega
    have hle1 : (B.biUnion P).card ≤ t + 1 := by omega
    have hle2 : t + 1 ≤ Fintype.card (Fin K) := by rw [Fintype.card_fin]; omega
    obtain ⟨U, hBU, hUc⟩ := Finset.exists_superset_card_eq hle1 hle2
    apply hL
    refine ⟨t, Finset.mem_range.mpr htcap, B,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ht⟩,
      U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hUc⟩, ?_⟩
    intro i hiB
    have hiA := hBA hiB
    have hsub : P i ⊆ (L i).1 ∩ U := Finset.subset_inter (hP i hiA).1
      ((Finset.subset_biUnion_of_mem P hiB).trans hBU)
    exact (hP i hiA).2.trans (Finset.card_le_card hsub)
  obtain ⟨f, hfinj, hfmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (fun i : {i // i ∈ A} => P i.1)).mp <| by
      intro s
      have hsub : s.image Subtype.val ⊆ A := fun x hx => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact i.2
      have hle := hhall (s.image Subtype.val) hsub
      rw [Finset.card_image_of_injective s Subtype.val_injective] at hle
      refine hle.trans_eq (congrArg Finset.card ?_)
      ext x; simp
  refine ⟨fun i => if hi : i ∈ A then f ⟨i, hi⟩ else ⟨0, by omega⟩, ?_, ?_⟩
  · intro i hi; simp [hi, hfmem ⟨i, hi⟩]
  · intro i hi j hj hij
    simp only [hi, hj, ↓reduceDIte] at hij
    exact congrArg Subtype.val (hfinj hij)

end JSP496
