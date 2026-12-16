module

public import JSP496.Probability

@[expose] public section

/- G01: sparse placement family of `t = ⌈exp(z^2)⌉₊` subsets of `Fin d` of size `f`,
   with pairwise intersections strictly `< f / (4 * L)`. -/

namespace JSP496

open scoped BigOperators
open Filter OAI.LeanBlast.SecondKahnKalai

attribute [local instance] Classical.propDecidable

noncomputable section

/-- Marginal pairwise probability under an i.i.d. `FiniteLaw`: for `i ≠ j`,
    `Pr[P (ω i) (ω j)] = E_a[ Pr_b[P a b] ]`. -/
theorem finiteLaw_iid_pair_prob {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω) {t : ℕ} {i j : Fin t} (hij : i ≠ j) (P : Ω → Ω → Prop) :
    (FiniteLaw.iid μ t).prob (fun ω => P (ω i) (ω j)) ≤
      μ.expectation (fun a => μ.prob (fun b => P a b)) := by
  let S : Finset Ω := Finset.univ
  calc (FiniteLaw.iid μ t).prob (fun ω => P (ω i) (ω j))
      ≤ (FiniteLaw.iid μ t).prob (fun ω => ∃ a ∈ S, ω i = a ∧ P a (ω j)) :=
        (FiniteLaw.iid μ t).prob_mono fun ω hω => ⟨ω i, Finset.mem_univ _, rfl, hω⟩
    _ ≤ ∑ a ∈ S, (FiniteLaw.iid μ t).prob (fun ω => ω i = a ∧ P a (ω j)) :=
        finiteLaw_prob_exists_mem_le _ S _
    _ = ∑ a ∈ S, μ.weight a * μ.prob (fun b => P a b) := by
        apply Finset.sum_congr rfl
        intro a _
        let Q : Fin t → Ω → Prop := fun k x =>
          if k = i then x = a else if k = j then P a x else True
        have heq : (FiniteLaw.iid μ t).prob (fun ω => ω i = a ∧ P a (ω j)) =
            (FiniteLaw.pi (fun _ : Fin t => μ)).prob (fun ω => ∀ k ∈ ({i, j} : Finset (Fin t)), Q k (ω k)) := by
          unfold FiniteLaw.iid FiniteLaw.prob
          apply Finset.sum_congr rfl
          intro ω _
          have hiff : (ω i = a ∧ P a (ω j)) ↔ ∀ k ∈ ({i, j} : Finset (Fin t)), Q k (ω k) := by
            simp [Q, hij.symm]
          split_ifs with h1 h2 h2
          · rfl
          · exact absurd (hiff.mp h1) h2
          · exact absurd (hiff.mpr h2) h1
          · rfl
        rw [heq, finiteLaw_pi_prob_forall_mem, Finset.prod_pair hij]
        have hQi : μ.prob (Q i) = μ.weight a := by
          unfold FiniteLaw.prob
          simp [Q, Finset.sum_ite_eq']
        have hQj : μ.prob (Q j) = μ.prob (fun b => P a b) := by
          unfold FiniteLaw.prob
          simp [Q, hij.symm]
        rw [hQi, hQj]

/-- For fixed `A : Finset (Fin d)` of card `f`, a uniform `f`-subset `B` meets `A` in `≥ r`
    elements with probability `≤ C(f, r) * (f / d)^r`. -/
theorem uniform_powersetCard_inter_ge_le {d f r : ℕ} (hd : 0 < d) (hfd : f ≤ d)
    [hne : Nonempty {B : Finset (Fin d) // B.card = f}]
    (A : Finset (Fin d)) (hA : A.card = f) :
    (FiniteLaw.uniform {B : Finset (Fin d) // B.card = f}).prob (fun B => r ≤ (A ∩ B.1).card) ≤
      (Nat.choose f r : ℝ) * ((f : ℝ) / (d : ℝ)) ^ r := by
  let Ω := {B : Finset (Fin d) // B.card = f}
  have _ : Nonempty Ω := hne
  have hcardΩ : Fintype.card Ω = Nat.choose d f := by
    rw [show Fintype.card Ω = (Finset.univ.powersetCard f).card from
      Fintype.card_of_subtype (Finset.univ.powersetCard f)
        (fun B => by simp [Finset.mem_powersetCard])]
    simp [Finset.card_powersetCard]
  have himp : ∀ B : Ω, r ≤ (A ∩ B.1).card →
      ∃ U ∈ A.powersetCard r, U ⊆ B.1 := by
    intro B hB
    obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hB
    exact ⟨U, Finset.mem_powersetCard.mpr ⟨hUsub.trans Finset.inter_subset_left, hUcard⟩,
      hUsub.trans Finset.inter_subset_right⟩
  change (FiniteLaw.uniform Ω).prob (fun B => r ≤ (A ∩ B.1).card) ≤ _
  let μΩ := FiniteLaw.uniform Ω
  have h1 : μΩ.prob (fun B => r ≤ (A ∩ B.1).card) ≤
      μΩ.prob (fun B => ∃ U ∈ A.powersetCard r, U ⊆ B.1) := μΩ.prob_mono himp
  have h2 : μΩ.prob (fun B => ∃ U ∈ A.powersetCard r, U ⊆ B.1) ≤
      ∑ U ∈ A.powersetCard r, μΩ.prob (fun B => U ⊆ B.1) :=
    finiteLaw_prob_exists_mem_le μΩ (A.powersetCard r) (fun U B => U ⊆ B.1)
  have h3 : ∑ U ∈ A.powersetCard r, μΩ.prob (fun B => U ⊆ B.1) ≤
      ∑ _U ∈ A.powersetCard r, ((f : ℝ) / (d : ℝ)) ^ r := by
        apply Finset.sum_le_sum
        intro U hU
        have hUr : U.card = r := (Finset.mem_powersetCard.mp hU).2
        dsimp only [μΩ]
        rw [FiniteLaw.uniform_prob, hcardΩ]
        calc _ = (((Finset.univ.powersetCard f).filter fun B : Finset (Fin d) => U ⊆ B).card : ℝ) /
              (Nat.choose d f : ℝ) := by
                congr 1
                norm_cast
                apply Finset.card_bij (fun B _ => B.1)
                · intro B hB; simp only [Finset.mem_filter, Finset.mem_powersetCard] at hB ⊢
                  exact ⟨⟨Finset.subset_univ _, B.2⟩, hB.2⟩
                · intro B₁ _ B₂ _ heq; exact Subtype.ext heq
                · intro B hB; simp only [Finset.mem_filter, Finset.mem_powersetCard] at hB ⊢
                  exact ⟨⟨B, hB.1.2⟩, ⟨Finset.mem_univ _, hB.2⟩, rfl⟩
          _ ≤ ((f : ℝ) / (d : ℝ)) ^ r := by
                rw [← hUr]
                exact P02_without_replacement d f U hd hfd
  have h4 : ∑ _U ∈ A.powersetCard r, ((f : ℝ) / (d : ℝ)) ^ r =
      (Nat.choose f r : ℝ) * ((f : ℝ) / (d : ℝ)) ^ r := by
    rw [Finset.sum_const, Finset.card_powersetCard, hA, nsmul_eq_mul]
  linarith

/-- G01: placement design with the exact strict intersection requirement. -/
theorem G01_sparse_placements :
    ∀ᶠ b : ℕ in atTop, ∀ᶠ z : ℝ in atTop,
      let L : ℕ := b ^ 2
      let f : ℕ := ⌈(b : ℝ) ^ 4 * z ^ 2⌉₊
      let d : ℕ := L ^ 2 * f
      let t : ℕ := ⌈Real.exp (z ^ 2)⌉₊
      ∃ S : Fin t → Finset (Fin d),
        (∀ i, (S i).card = f) ∧
        (∀ i j, i ≠ j → ((S i ∩ S j).card : ℝ) < (f : ℝ) / (4 * (L : ℝ))) := by
  filter_upwards [eventually_ge_atTop (6 : ℕ)] with b hb
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with z hz
  intro L f d t
  have hbR : (6 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hL : 36 ≤ L := by dsimp [L]; nlinarith
  have hLR : (36 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hf_ge : (b : ℝ) ^ 4 * z ^ 2 ≤ (f : ℝ) := Nat.le_ceil _
  have hf_posR : (1 : ℝ) ≤ (f : ℝ) := by
    have hb4 : (1 : ℝ) ≤ (b : ℝ) ^ 4 := one_le_pow₀ (by linarith)
    have hz2' : (1 : ℝ) ≤ z ^ 2 := by nlinarith
    nlinarith
  have hf_pos : 0 < f := by exact_mod_cast hf_posR
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have hfd : f ≤ d := by
    dsimp [d]
    exact Nat.le_mul_of_pos_left f (by positivity)
  let r : ℕ := ⌈(f : ℝ) / (4 * (L : ℝ))⌉₊
  have hr_ge : (f : ℝ) / (4 * (L : ℝ)) ≤ (r : ℝ) := Nat.le_ceil _
  have hr_posR : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le (by positivity) hr_ge
  have hr_pos : 1 ≤ r := by exact_mod_cast hr_posR
  have hr_z2 : 9 * z ^ 2 ≤ (r : ℝ) := by
    have hLsq : (L : ℝ) = (b : ℝ) ^ 2 := by dsimp [L]; push_cast; ring
    have h1 : (b : ℝ) ^ 2 * z ^ 2 / 4 ≤ (f : ℝ) / (4 * (L : ℝ)) := by
      rw [hLsq, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ b by linarith) 2]
    have hb2 : (36 : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
    nlinarith
  let Ω := {B : Finset (Fin d) // B.card = f}
  have _ : Nonempty {B : Finset (Fin d) // B.card = f} := by
    obtain ⟨B, _, hB⟩ := Finset.exists_subset_card_eq
      (show f ≤ (Finset.univ : Finset (Fin d)).card by simpa)
    exact ⟨⟨B, hB⟩⟩
  have _ : Nonempty Ω := ‹_›
  let μ := FiniteLaw.uniform Ω
  let ν := FiniteLaw.iid μ t
  have hbase : (Real.exp 1 * (f : ℝ) / (r : ℝ)) * ((f : ℝ) / (d : ℝ)) ≤ Real.exp (-1) := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hdR : (d : ℝ) = (L : ℝ) ^ 2 * (f : ℝ) := by dsimp [d]; push_cast; ring
    have h1 : (f : ℝ) / (r : ℝ) ≤ 4 * (L : ℝ) := by
      have hmul : (f : ℝ) ≤ (r : ℝ) * (4 * (L : ℝ)) := (div_le_iff₀ (by positivity)).mp hr_ge
      rw [div_le_iff₀ hr_posR]
      linarith
    have h2 : (f : ℝ) / (d : ℝ) = 1 / (L : ℝ) ^ 2 := by
      rw [hdR]; field_simp
    have h3 : (Real.exp 1 * (f : ℝ) / (r : ℝ)) * ((f : ℝ) / (d : ℝ)) ≤
        Real.exp 1 * (4 * (L : ℝ)) * (1 / (L : ℝ) ^ 2) := by
      rw [h2, show Real.exp 1 * (f : ℝ) / (r : ℝ) = Real.exp 1 * ((f : ℝ) / (r : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le) (by positivity)
    have h4 : Real.exp 1 * (4 * (L : ℝ)) * (1 / (L : ℝ) ^ 2) = 4 * Real.exp 1 / (L : ℝ) := by
      field_simp
    have h5 : 4 * Real.exp 1 / (L : ℝ) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hLpos (by norm_num)]
      linarith
    have h6 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 1) he3.le
    linarith
  have hpair_bound : ∀ i j : Fin t, i ≠ j →
      ν.prob (fun S => ¬ ((S i).1 ∩ (S j).1).card < (f : ℝ) / (4 * (L : ℝ))) ≤
        Real.exp (-9 * z ^ 2) := by
    intro i j hij
    have hmono : ν.prob (fun S => ¬ (((S i).1 ∩ (S j).1).card : ℝ) < (f : ℝ) / (4 * (L : ℝ))) ≤
        ν.prob (fun S => r ≤ ((S i).1 ∩ (S j).1).card) := by
      apply ν.prob_mono
      intro S hS
      exact Nat.ceil_le.mpr (le_of_not_gt hS)
    have hstep := finiteLaw_iid_pair_prob μ hij (fun A B : Ω => r ≤ (A.1 ∩ B.1).card)
    have hq : (Nat.choose f r : ℝ) * ((f : ℝ) / (d : ℝ)) ^ r ≤ Real.exp (-9 * z ^ 2) := by
      calc (Nat.choose f r : ℝ) * ((f : ℝ) / (d : ℝ)) ^ r
          ≤ (Real.exp 1 * (f : ℝ) / (r : ℝ)) ^ r * ((f : ℝ) / (d : ℝ)) ^ r :=
            mul_le_mul_of_nonneg_right (choose_le_exp_pow f r hr_pos) (by positivity)
        _ = ((Real.exp 1 * (f : ℝ) / (r : ℝ)) * ((f : ℝ) / (d : ℝ))) ^ r := (mul_pow _ _ _).symm
        _ ≤ (Real.exp (-1)) ^ r := pow_le_pow_left₀ (by positivity) hbase r
        _ = Real.exp (-(r : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-9 * z ^ 2) := Real.exp_le_exp.mpr (by linarith)
    calc ν.prob (fun S => ¬ (((S i).1 ∩ (S j).1).card : ℝ) < (f : ℝ) / (4 * (L : ℝ)))
        ≤ ν.prob (fun S => r ≤ ((S i).1 ∩ (S j).1).card) := hmono
      _ ≤ μ.expectation (fun A => μ.prob (fun B => r ≤ (A.1 ∩ B.1).card)) := hstep
      _ ≤ μ.expectation (fun _ => Real.exp (-9 * z ^ 2)) := by
          apply μ.expectation_mono
          intro A
          exact (uniform_powersetCard_inter_ge_le hd_pos hfd A.1 A.2).trans hq
      _ = Real.exp (-9 * z ^ 2) := μ.expectation_const _
  let badPairs : Finset (Fin t × Fin t) := Finset.univ.filter fun p => p.1 ≠ p.2
  have htotal : ν.prob (fun S => ∃ p ∈ badPairs,
      ¬ (((S p.1).1 ∩ (S p.2).1).card : ℝ) < (f : ℝ) / (4 * (L : ℝ))) < 1 := by
    have hsum := finiteLaw_prob_exists_mem_le ν badPairs
      (fun p S => ¬ (((S p.1).1 ∩ (S p.2).1).card : ℝ) < (f : ℝ) / (4 * (L : ℝ)))
    have hcard : (badPairs.card : ℝ) ≤ (t : ℝ) ^ 2 := by
      exact_mod_cast (by
        calc badPairs.card ≤ Fintype.card (Fin t × Fin t) := Finset.card_le_univ _
          _ = t ^ 2 := by simp [sq])
    have ht_le : (t : ℝ) ≤ 2 * Real.exp (z ^ 2) := by
      have hceil : (t : ℝ) < Real.exp (z ^ 2) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
      have hexp1 : (1 : ℝ) ≤ Real.exp (z ^ 2) := Real.one_le_exp (by positivity)
      linarith
    have ht2 : (t : ℝ) ^ 2 ≤ 4 * Real.exp (2 * z ^ 2) := by
      calc (t : ℝ) ^ 2 ≤ (2 * Real.exp (z ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) ht_le 2
        _ = 4 * Real.exp (2 * z ^ 2) := by rw [mul_pow, ← Real.exp_nat_mul]; ring
    have hexp_lt : 4 * Real.exp (2 * z ^ 2) * Real.exp (-9 * z ^ 2) < 1 := by
      rw [mul_assoc, ← Real.exp_add]
      have hz2 : (4 : ℝ) ≤ z ^ 2 := by nlinarith
      have hle : Real.exp (2 * z ^ 2 + -9 * z ^ 2) ≤ Real.exp (-2) :=
        Real.exp_le_exp.mpr (by linarith)
      have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h4e : 4 * Real.exp (-2) < 1 := by
        rw [Real.exp_neg, show Real.exp 2 = (Real.exp 1) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
        have hsq : (4 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
        rw [mul_inv_lt_iff₀ (by positivity), one_mul]
        exact hsq
      linarith
    calc ν.prob (fun S => ∃ p ∈ badPairs,
            ¬ (((S p.1).1 ∩ (S p.2).1).card : ℝ) < (f : ℝ) / (4 * (L : ℝ)))
        ≤ ∑ p ∈ badPairs, ν.prob (fun S =>
            ¬ (((S p.1).1 ∩ (S p.2).1).card : ℝ) < (f : ℝ) / (4 * (L : ℝ))) := hsum
      _ ≤ ∑ _p ∈ badPairs, Real.exp (-9 * z ^ 2) :=
          Finset.sum_le_sum fun p hp => hpair_bound p.1 p.2 (Finset.mem_filter.mp hp).2
      _ = (badPairs.card : ℝ) * Real.exp (-9 * z ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * Real.exp (2 * z ^ 2) * Real.exp (-9 * z ^ 2) :=
          mul_le_mul_of_nonneg_right (hcard.trans ht2) (Real.exp_pos _).le
      _ < 1 := hexp_lt
  obtain ⟨S, hS⟩ := finiteLaw_exists_not_of_prob_lt_one ν htotal
  refine ⟨fun i => (S i).1, fun i => (S i).2, fun i j hij => ?_⟩
  by_contra hbad
  exact hS ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, hbad⟩

end

end JSP496
