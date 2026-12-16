module

public import JSP496.T02_Blowup
public import JSP496.Probability
public import Mathlib.Tactic.Ring

@[expose] public section

/- T03: Local dense-set avoiding lemma under independent uniform fibre bijections.
   Matches `THRESHOLD.md` §"The local graph on an edge" and
   `Blueprint/JSP496-T03-*.v0.md`. -/

namespace JSP496

open scoped BigOperators
open OAI.LeanBlast.SecondKahnKalai

attribute [local instance] Classical.propDecidable

/-- A fibre-permuted placement of `cliqueBlowup u H'` succeeds for a physical vertex
    set `W` (given per fibre as `W α ⊆ Fin m`) if there is a `MIS` `I` of `cliqueBlowup u H'`
    whose image under `π` lands inside `W` and touches at least two distinct fibres. -/
def LocalSuccess {s m u : ℕ} (H' : SimpleGraph (Fin s × Fin m))
    (W : BlowupFibre s u → Finset (Fin m))
    (π : BlowupFibre s u → Equiv.Perm (Fin m)) : Prop :=
  ∃ I : Finset (BlowupFibre s u × Fin m),
    MIS (cliqueBlowup u H') I ∧
    (∀ a ∈ I, π a.1 a.2 ∈ W a.1) ∧
    ∃ a ∈ I, ∃ b ∈ I, a.1 ≠ b.1

/-- Deterministic bridge: if fewer than `lam * m` vertices of `H'` are "bad" (missing
    an entire half `h ∈ Fin 2` in `W`) and `2 ≤ lam * m`, then `LocalSuccess` holds. -/
private lemma localSuccess_of_few_bad {s m u : ℕ} (H' : SimpleGraph (Fin s × Fin m))
    (lam : ℝ) (hMIS : MISLower H' (lam * (m : ℝ))) (hTau : TauLower H' (lam * (m : ℝ)))
    (h2 : 2 ≤ lam * (m : ℝ))
    (W : BlowupFibre s u → Finset (Fin m))
    (π : BlowupFibre s u → Equiv.Perm (Fin m))
    (hbad : ((Finset.univ.filter fun v : Fin s × Fin m =>
        ∃ h : Fin 2, ∀ r : Fin u, π (v.1, (h, r)) v.2 ∉ W (v.1, (h, r))).card : ℝ) <
      lam * (m : ℝ)) :
    LocalSuccess H' W π := by
  let bad : Finset (Fin s × Fin m) := Finset.univ.filter fun v =>
    ∃ h : Fin 2, ∀ r : Fin u, π (v.1, (h, r)) v.2 ∉ W (v.1, (h, r))
  have hnotHit : ¬ Hits H' bad := fun hH => not_le_of_gt hbad (hTau bad hH)
  unfold Hits at hnotHit
  push Not at hnotHit
  obtain ⟨S, hS, hSdisj⟩ := hnotHit
  have hgood : ∀ v ∈ S, ∀ h : Fin 2, ∃ r : Fin u, π (v.1, (h, r)) v.2 ∈ W (v.1, (h, r)) := by
    intro v hv h
    have hvnot : v ∉ bad := fun hvb => hSdisj v hv hvb
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_forall,
      not_not] at hvnot
    exact hvnot h
  have hScard_r : (2 : ℝ) ≤ (S.card : ℝ) := h2.trans (hMIS S hS)
  have hScard : 1 < S.card := by exact_mod_cast (by linarith : (1 : ℝ) < (S.card : ℝ))
  obtain ⟨v₀, hv₀, v₁, hv₁, hne⟩ := Finset.one_lt_card.mp hScard
  let pick : Fin s × Fin m → Fin 2 × Fin u := fun v =>
    if hv : v ∈ S then
      if v = v₀ then (0, Classical.choose (hgood v hv 0))
      else (1, Classical.choose (hgood v hv 1))
    else (0, Classical.choose (hgood v₀ hv₀ 0))
  refine ⟨S.image fun v => ((v.1, pick v), v.2), cliqueBlowup_mis_lift H' S hS pick, ?_, ?_⟩
  · intro a ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
    dsimp only [pick]
    rw [dite_eq_left hv]
    by_cases hvv : v = v₀
    · rw [ite_eq_left hvv]; exact Classical.choose_spec (hgood v hv 0)
    · rw [ite_eq_right hvv]; exact Classical.choose_spec (hgood v hv 1)
  · refine ⟨((v₀.1, pick v₀), v₀.2), Finset.mem_image_of_mem _ hv₀,
      ((v₁.1, pick v₁), v₁.2), Finset.mem_image_of_mem _ hv₁, ?_⟩
    intro heq
    have h2eq : pick v₀ = pick v₁ := congrArg Prod.snd heq
    have h0 : (pick v₀).1 = (0 : Fin 2) := by simp [pick, hv₀]
    have h1 : (pick v₁).1 = (1 : Fin 2) := by simp [pick, hv₁, hne.symm]
    have : (0 : Fin 2) = 1 := h0.symm.trans ((congrArg Prod.fst h2eq).trans h1)
    exact absurd this (by decide)

private lemma sum_fibre_slice_card {s m u : ℕ} (T₀ T₁ : Finset (Fin s × Fin m)) :
    ∑ α : BlowupFibre s u,
      (((if α.2.1 = 0 then T₀ else T₁).filter fun v => v.1 = α.1).image Prod.snd).card =
      u * (T₀.card + T₁.card) := by
  have hinner : ∀ (A : Finset (Fin s × Fin m)) (c : Fin s),
      ((A.filter fun v => v.1 = c).image Prod.snd).card = (A.filter fun v => v.1 = c).card := by
    intro A c
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hab
  have hpart_sum : ∀ A : Finset (Fin s × Fin m),
      ∑ c : Fin s, (A.filter fun v => v.1 = c).card = A.card := by
    intro A
    have h := Finset.sum_fiberwise_of_maps_to (s := A) (t := (Finset.univ : Finset (Fin s)))
      (g := Prod.fst) (f := fun _ => (1 : ℕ)) (fun _ _ => Finset.mem_univ _)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h; exact h
  simp_rw [hinner]
  rw [Fintype.sum_prod_type]
  calc ∑ c : Fin s, ∑ hr : Fin 2 × Fin u,
          ((if hr.1 = 0 then T₀ else T₁).filter fun v => v.1 = c).card
      = ∑ c : Fin s, u * ((T₀.filter fun v => v.1 = c).card +
          (T₁.filter fun v => v.1 = c).card) := by
        apply Finset.sum_congr rfl; intro c _
        rw [Fintype.sum_prod_type, Fin.sum_univ_two]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
        ring
    _ = u * (∑ c : Fin s, (T₀.filter fun v => v.1 = c).card +
          ∑ c : Fin s, (T₁.filter fun v => v.1 = c).card) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = u * (T₀.card + T₁.card) := by rw [hpart_sum T₀, hpart_sum T₁]

/-- T03: Choose `u ≥ 1` depending only on `s, lam, ρ`. For every sufficiently large `m`
    (explicitly `2 ≤ lam * m`), every balanced `s`-partite graph `H'` with `i, τ ≥ lam * m`,
    and every `W` having at least `ρ * m / 2` vertices in every fibre, independent uniform
    fibre bijections fail `LocalSuccess` with probability at most `exp (-m)`. -/
theorem T03_local_avoid (s : ℕ) (lam ρ : ℝ)
    (hs : 0 < s) (hlam0 : 0 < lam) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ u : ℕ, 0 < u ∧
      ∀ (m : ℕ), 2 ≤ lam * (m : ℝ) →
        ∀ (H' : SimpleGraph (Fin s × Fin m)),
          MISLower H' (lam * (m : ℝ)) → TauLower H' (lam * (m : ℝ)) →
          ∀ (W : BlowupFibre s u → Finset (Fin m)),
            (∀ α, ρ * (m : ℝ) / 2 ≤ ((W α).card : ℝ)) →
            (FiniteLaw.pi fun _ : BlowupFibre s u =>
                FiniteLaw.uniform (Equiv.Perm (Fin m))).prob
              (fun π => ¬ LocalSuccess H' W π) ≤ Real.exp (-(m : ℝ)) := by
  let _ := hs
  let u : ℕ := max 1 ⌈(2 * (s : ℝ) * Real.log 2 + 1) / (ρ * lam / 2)⌉₊
  have hu1 : 1 ≤ u := le_max_left _ _
  have hρlam_pos : 0 < ρ * lam / 2 := by positivity
  have hu_ge : 2 * (s : ℝ) * Real.log 2 + 1 ≤ ρ * (u : ℝ) * lam / 2 := by
    have h1 : (2 * (s : ℝ) * Real.log 2 + 1) / (ρ * lam / 2) ≤ (u : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have h2 := (div_le_iff₀ hρlam_pos).mp h1
    linarith
  refine ⟨u, hu1, ?_⟩
  intro m hm H' hMIS hTau W hW
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by nlinarith
  have hm_pos : 0 < m := by exact_mod_cast hm_pos_r
  let j : ℕ := ⌈lam * (m : ℝ)⌉₊
  have hj_ge : lam * (m : ℝ) ≤ (j : ℝ) := Nat.le_ceil _
  let μ := FiniteLaw.pi fun _ : BlowupFibre s u => FiniteLaw.uniform (Equiv.Perm (Fin m))
  let badSet : (BlowupFibre s u → Equiv.Perm (Fin m)) → Finset (Fin s × Fin m) := fun π =>
    Finset.univ.filter fun v => ∃ h : Fin 2, ∀ r : Fin u, π (v.1, (h, r)) v.2 ∉ W (v.1, (h, r))
  -- If `¬ LocalSuccess`, then `j ≤ (badSet π).card`, giving `(T, T₀)` with `|T| = j`, `T₀ ⊆ T`.
  let certEvent : Finset (Fin s × Fin m) → Finset (Fin s × Fin m) →
      (BlowupFibre s u → Equiv.Perm (Fin m)) → Prop := fun T T₀ π =>
    ∀ α : BlowupFibre s u,
      ∀ x ∈ ((if α.2.1 = 0 then T₀ else T \ T₀).filter fun v => v.1 = α.1).image Prod.snd,
        π α x ∈ (W α)ᶜ
  have himp : ∀ π, ¬ LocalSuccess H' W π →
      ∃ T ∈ (Finset.univ : Finset (Fin s × Fin m)).powersetCard j,
        ∃ T₀ ∈ T.powerset, certEvent T T₀ π := by
    intro π hfail
    have hge_r : lam * (m : ℝ) ≤ ((badSet π).card : ℝ) := by
      by_contra hlt; exact hfail (localSuccess_of_few_bad H' lam hMIS hTau hm W π (lt_of_not_ge hlt))
    have hge : j ≤ (badSet π).card := Nat.ceil_le.mpr hge_r
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge
    let T₀ : Finset (Fin s × Fin m) := T.filter fun v =>
      ∀ r : Fin u, π (v.1, (0, r)) v.2 ∉ W (v.1, (0, r))
    refine ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩,
      T₀, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    intro α x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hvA, hvc⟩ := Finset.mem_filter.mp hv
    simp only [Finset.mem_compl]
    rcases α with ⟨c₀, ⟨b, r₀⟩⟩
    dsimp only at hvA hvc ⊢
    subst hvc
    fin_cases b
    · simp only [Fin.zero_eta, ite_true, T₀, Finset.mem_filter] at hvA
      exact hvA.2 r₀
    · simp only [Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ite_false,
        Finset.mem_sdiff, T₀, Finset.mem_filter] at hvA
      have hvb := (Finset.mem_filter.mp (hTsub hvA.1)).2
      obtain ⟨h, hh⟩ := hvb
      fin_cases h
      · exact absurd ⟨hvA.1, hh⟩ hvA.2
      · exact hh r₀
  have hcert : ∀ T ∈ (Finset.univ : Finset (Fin s × Fin m)).powersetCard j,
      ∀ T₀ ∈ T.powerset, μ.prob (certEvent T T₀) ≤ (1 - ρ / 2) ^ (u * j) := by
    intro T hT T₀ hT₀
    have hTc : T.card = j := (Finset.mem_powersetCard.mp hT).2
    have hT₀sub : T₀ ⊆ T := Finset.mem_powerset.mp hT₀
    let Q : BlowupFibre s u → Finset (Fin m) := fun α =>
      ((if α.2.1 = 0 then T₀ else T \ T₀).filter fun v => v.1 = α.1).image Prod.snd
    have hpi := finiteLaw_pi_prob_forall_mem
      (fun _ : BlowupFibre s u => FiniteLaw.uniform (Equiv.Perm (Fin m)))
      Finset.univ
      (fun α π => ∀ x ∈ Q α, π x ∈ (W α)ᶜ)
    have hprob_eq : μ.prob (certEvent T T₀) =
        ∏ α : BlowupFibre s u,
          (FiniteLaw.uniform (Equiv.Perm (Fin m))).prob (fun π => ∀ x ∈ Q α, π x ∈ (W α)ᶜ) := by
      convert hpi using 1
      congr 1; funext π; simp [certEvent, Q]
    rw [hprob_eq]
    have h1ρ : 0 ≤ 1 - ρ / 2 := by linarith
    have hprod_le : ∀ S : Finset (BlowupFibre s u),
        ∏ α ∈ S, (FiniteLaw.uniform (Equiv.Perm (Fin m))).prob
            (fun π => ∀ x ∈ Q α, π x ∈ (W α)ᶜ) ≤
          (1 - ρ / 2) ^ (∑ α ∈ S, (Q α).card) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
        have hstep : (FiniteLaw.uniform (Equiv.Perm (Fin m))).prob
            (fun π => ∀ x ∈ Q a, π x ∈ (W a)ᶜ) ≤ (1 - ρ / 2) ^ (Q a).card := by
          refine (perm_image_subset_prob hm_pos (Q a) (W a)ᶜ).trans ?_
          apply pow_le_pow_left₀ (by positivity)
          have hcc : ((W a)ᶜ).card = m - (W a).card := by
            rw [Finset.card_compl, Fintype.card_fin]
          have hle_m : (W a).card ≤ m := by simpa using Finset.card_le_univ (W a)
          rw [hcc, Nat.cast_sub hle_m, div_le_iff₀ hm_pos_r]
          linarith [hW a]
        exact mul_le_mul hstep ih (Finset.prod_nonneg fun _ _ => FiniteLaw.prob_nonneg _ _)
          (pow_nonneg h1ρ _)
    have hsum_q : ∑ α : BlowupFibre s u, (Q α).card = u * j := by
      have := sum_fibre_slice_card (u := u) T₀ (T \ T₀)
      have hcard_add : T₀.card + (T \ T₀).card = T.card := by
        rw [Finset.card_sdiff_of_subset hT₀sub]
        have := Finset.card_le_card hT₀sub; omega
      simpa [Q, hcard_add, hTc] using this
    simpa [hsum_q] using hprod_le Finset.univ
  have hsum_bound : μ.prob (fun π => ¬ LocalSuccess H' W π) ≤
      (Nat.choose (s * m) j : ℝ) * (2 : ℝ) ^ j * (1 - ρ / 2) ^ (u * j) := by
    calc μ.prob (fun π => ¬ LocalSuccess H' W π)
        ≤ μ.prob (fun π => ∃ T ∈ (Finset.univ : Finset (Fin s × Fin m)).powersetCard j,
            ∃ T₀ ∈ T.powerset, certEvent T T₀ π) := μ.prob_mono himp
      _ ≤ ∑ T ∈ (Finset.univ : Finset (Fin s × Fin m)).powersetCard j,
            ∑ T₀ ∈ T.powerset, μ.prob (certEvent T T₀) :=
          (finiteLaw_prob_exists_mem_le μ _ _).trans
            (Finset.sum_le_sum fun T _ => finiteLaw_prob_exists_mem_le μ _ _)
      _ ≤ ∑ T ∈ (Finset.univ : Finset (Fin s × Fin m)).powersetCard j,
            ∑ _T₀ ∈ T.powerset, (1 - ρ / 2) ^ (u * j) :=
          Finset.sum_le_sum fun T hT => Finset.sum_le_sum fun T₀ hT₀ => hcert T hT T₀ hT₀
      _ = ∑ _T ∈ (Finset.univ : Finset (Fin s × Fin m)).powersetCard j,
            (2 : ℝ) ^ j * (1 - ρ / 2) ^ (u * j) := by
          apply Finset.sum_congr rfl; intro T hT
          simp [Finset.sum_const, Finset.card_powerset, (Finset.mem_powersetCard.mp hT).2,
            nsmul_eq_mul]
      _ = (Nat.choose (s * m) j : ℝ) * (2 : ℝ) ^ j * (1 - ρ / 2) ^ (u * j) := by
          simp [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_assoc]
  by_cases hjsm : j ≤ s * m
  · have hch : (Nat.choose (s * m) j : ℝ) ≤ (2 : ℝ) ^ (s * m) := choose_le_two_pow (s * m) j
    have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (s * m) := pow_le_pow_right₀ (by norm_num) hjsm
    have h1ρ_exp : (1 - ρ / 2) ^ (u * j) ≤ Real.exp (-(ρ / 2) * ((u : ℝ) * (j : ℝ))) := by
      calc (1 - ρ / 2) ^ (u * j)
          ≤ (Real.exp (-(ρ / 2))) ^ (u * j) :=
            pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg (ρ / 2)) _
        _ = Real.exp (-(ρ / 2) * ((u : ℝ) * (j : ℝ))) := by
            rw [← Real.exp_nat_mul]; push_cast; ring_nf
    have h2_exp : (2 : ℝ) ^ (s * m) * (2 : ℝ) ^ (s * m) =
        Real.exp (2 * (s : ℝ) * Real.log 2 * (m : ℝ)) := by
      rw [← pow_add, ← two_mul]
      conv_lhs => rw [show (2 : ℝ) = Real.exp (Real.log 2) from
        (Real.exp_log (by norm_num : (0 : ℝ) < 2)).symm, ← Real.exp_nat_mul]
      push_cast; ring_nf
    have hu_nonneg : (0 : ℝ) ≤ ρ / 2 * (u : ℝ) := by positivity
    have hexp_le : 2 * (s : ℝ) * Real.log 2 * (m : ℝ) + -(ρ / 2) * ((u : ℝ) * (j : ℝ)) ≤
        -(m : ℝ) := by
      have h1 : (ρ / 2 * (u : ℝ)) * (lam * (m : ℝ)) ≤ (ρ / 2 * (u : ℝ)) * (j : ℝ) :=
        mul_le_mul_of_nonneg_left hj_ge hu_nonneg
      nlinarith
    calc μ.prob (fun π => ¬ LocalSuccess H' W π)
        ≤ (2 : ℝ) ^ (s * m) * (2 : ℝ) ^ (s * m) * Real.exp (-(ρ / 2) * ((u : ℝ) * (j : ℝ))) := by
          refine hsum_bound.trans ?_
          exact mul_le_mul (mul_le_mul hch h2j (by positivity) (by positivity)) h1ρ_exp
            (pow_nonneg (by linarith) _) (by positivity)
      _ = Real.exp (2 * (s : ℝ) * Real.log 2 * (m : ℝ) + -(ρ / 2) * ((u : ℝ) * (j : ℝ))) := by
          rw [h2_exp, ← Real.exp_add]
      _ ≤ Real.exp (-(m : ℝ)) := Real.exp_le_exp.mpr hexp_le
  · have hzero : Nat.choose (s * m) j = 0 := Nat.choose_eq_zero_of_lt (lt_of_not_ge hjsm)
    rw [hzero] at hsum_bound
    simp only [Nat.cast_zero, zero_mul] at hsum_bound
    exact hsum_bound.trans (Real.exp_pos _).le

end JSP496
