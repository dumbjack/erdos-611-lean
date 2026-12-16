module

public import JSP496.S06_PhaseSeed
public import JSP496.Twins
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# S07: Fixed-Size Index Graph `H`

Builds, for every sufficiently large `b` and every sufficiently large `a`, an
`a`-vertex graph `H` (the unlifted old forest graph at scale `z = (1 - 1/b) * a`,
padded to size `a` by independent twin copies of leaf `0`) together with its
original-leaf independent set `P` (excluding newly added twins).
-/

namespace JSP496

open Filter OAI.LeanBlast.SecondKahnKalai
open scoped BigOperators Classical

noncomputable section

/-- Real-arithmetic bridge extracting `TauStrict` for `oldGraph` from the
    unlifted Bernoulli tail bound `S06_old_tail`. -/
private lemma tau_lower_from_tail {b a m h t : ℕ}
    (hb : 1000 ≤ b) (ha : 10 ≤ a)
    (hm_pos : 0 < m) (hm_le_a : (m : ℝ) ≤ (a : ℝ)) (hm_half : (a : ℝ) / 2 ≤ (m : ℝ))
    (hh10 : 10 ≤ h) (hh_log : (h : ℝ) ≤ Real.log (m : ℝ))
    (hpow : (1 / (b : ℝ) ^ 39) ^ t ≤ Real.exp (-(m : ℝ) / ((b : ℝ) ^ 30 * ((h : ℝ) + 2) ^ 12))) :
    (1 / (8 * (39 * Real.log (b : ℝ)) * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12)) *
        (a : ℝ) / (Real.log (a : ℝ)) ^ 12 < (t : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have ha_gt1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (show 1 < a by omega)
  have hm_pos' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt1
  have hloga : 0 < Real.log (a : ℝ) := Real.log_pos ha_gt1
  set q : ℝ := 1 / (b : ℝ) ^ 39
  have hq_pos : 0 < q := by positivity
  have hlog_ineq : Real.log (q ^ t) ≤ -(m : ℝ) / ((b : ℝ) ^ 30 * ((h : ℝ) + 2) ^ 12) := by
    have h1 := Real.log_le_log (pow_pos hq_pos t) hpow
    rwa [Real.log_exp] at h1
  have hlogq : Real.log q = -(39 * Real.log (b : ℝ)) := by
    simp only [q, one_div, Real.log_inv, Real.log_pow]
    push_cast; ring
  rw [Real.log_pow, hlogq] at hlog_ineq
  have hlin : (m : ℝ) / ((b : ℝ) ^ 30 * ((h : ℝ) + 2) ^ 12) ≤
      (t : ℝ) * (39 * Real.log (b : ℝ)) := by
    rw [neg_div] at hlog_ineq
    linarith
  have hh_log_a : (h : ℝ) ≤ Real.log (a : ℝ) := hh_log.trans (Real.log_le_log hm_pos' hm_le_a)
  have hh2_le : (h : ℝ) + 2 ≤ 2 * Real.log (a : ℝ) := by
    have : (10 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh10
    linarith
  have hpow12 : ((h : ℝ) + 2) ^ 12 ≤ (2 : ℝ) ^ 12 * (Real.log (a : ℝ)) ^ 12 := by
    calc ((h : ℝ) + 2) ^ 12 ≤ (2 * Real.log (a : ℝ)) ^ 12 :=
          pow_le_pow_left₀ (by positivity) hh2_le 12
      _ = (2 : ℝ) ^ 12 * (Real.log (a : ℝ)) ^ 12 := mul_pow _ _ _
  have hden_pos1 : 0 < (b : ℝ) ^ 30 * ((h : ℝ) + 2) ^ 12 := by positivity
  have hden_pos2 : 0 < (b : ℝ) ^ 30 * ((2 : ℝ) ^ 12 * (Real.log (a : ℝ)) ^ 12) := by positivity
  have hden_le : (b : ℝ) ^ 30 * ((h : ℝ) + 2) ^ 12 ≤
      (b : ℝ) ^ 30 * ((2 : ℝ) ^ 12 * (Real.log (a : ℝ)) ^ 12) :=
    mul_le_mul_of_nonneg_left hpow12 (by positivity)
  have hmid : (a : ℝ) / 2 / ((b : ℝ) ^ 30 * ((2 : ℝ) ^ 12 * (Real.log (a : ℝ)) ^ 12)) ≤
      (t : ℝ) * (39 * Real.log (b : ℝ)) := by
    calc (a : ℝ) / 2 / ((b : ℝ) ^ 30 * ((2 : ℝ) ^ 12 * (Real.log (a : ℝ)) ^ 12))
        ≤ (m : ℝ) / ((b : ℝ) ^ 30 * ((2 : ℝ) ^ 12 * (Real.log (a : ℝ)) ^ 12)) :=
          div_le_div_of_nonneg_right hm_half hden_pos2.le
      _ ≤ (m : ℝ) / ((b : ℝ) ^ 30 * ((h : ℝ) + 2) ^ 12) :=
          div_le_div_of_nonneg_left hm_pos'.le hden_pos1 hden_le
      _ ≤ (t : ℝ) * (39 * Real.log (b : ℝ)) := hlin
  have h39 : 0 < 39 * Real.log (b : ℝ) := by positivity
  have hstrict :
      (1 / (8 * (39 * Real.log (b : ℝ)) * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12)) *
          (a : ℝ) / (Real.log (a : ℝ)) ^ 12 * (39 * Real.log (b : ℝ)) <
      (a : ℝ) / 2 / ((b : ℝ) ^ 30 * ((2 : ℝ) ^ 12 * (Real.log (a : ℝ)) ^ 12)) := by
    have hdiff :
        (a : ℝ) / 2 / ((b : ℝ) ^ 30 * ((2 : ℝ) ^ 12 * (Real.log (a : ℝ)) ^ 12)) -
        (1 / (8 * (39 * Real.log (b : ℝ)) * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12)) *
          (a : ℝ) / (Real.log (a : ℝ)) ^ 12 * (39 * Real.log (b : ℝ)) =
        3 * (a : ℝ) / (8 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12 * (Real.log (a : ℝ)) ^ 12) := by
      field_simp
      ring
    have hpos_diff : 0 < 3 * (a : ℝ) / (8 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12 * (Real.log (a : ℝ)) ^ 12) := by
      positivity
    linarith
  nlinarith

/-- If `T` hits `oldGraph FS L`, then `(1 / b^39) ^ T.card` is bounded by `S06_old_tail`. -/
private lemma oldGraph_hits_pow_le {b : ℕ} {z : ℝ} (P : ForestParams b z)
    (L : SlotLists (ForestSpec.ofParams P))
    (hhall : ∀ j : Fin P.h, RobustHall (P.r (j.val + 1)) (P.K (j.val + 1)) (P.cap (j.val + 1)) (L j))
    (T : Finset (OldVert (ForestSpec.ofParams P) L))
    (hT : Hits (oldGraph (ForestSpec.ofParams P) L) T) :
    (1 / (b : ℝ) ^ 39) ^ T.card ≤
      Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 30 * ((P.h : ℝ) + 2) ^ 12)) := by
  let FS := ForestSpec.ofParams P
  have hb' := P.hb
  have hL16 : ∀ j x, (L j x).card = 16 := fun j => (hhall j).1
  set q : ℝ := 1 / (b : ℝ) ^ 39
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    simp only [q]
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ b by omega))
  let μ := bernoulliLaw (X := OldVert FS L) q hq0 hq1
  have hsub_eq : q ^ T.card = bernoulliProbability (X := OldVert FS L) q (fun D => T ⊆ D) :=
    (bernoulliProbability_subset (X := OldVert FS L) q T).symm
  have himp : ∀ D : Finset (OldVert FS L), T ⊆ D → ¬ Repairable FS L P.cap D := fun D hTD hrep =>
    S05_not_hits_of_repairable FS L P.cap D hhall hrep (hits_mono hT hTD)
  calc q ^ T.card
      = μ.prob (fun D => T ⊆ D) := hsub_eq
    _ ≤ μ.prob (fun D => ¬ Repairable FS L P.cap D) := μ.prob_mono himp
    _ ≤ Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 30 * ((P.h : ℝ) + 2) ^ 12)) :=
        S06_old_tail P L hL16 hq0 le_rfl

/-- Pull back a hitting set along an equivalence `e : V ≃ W`. -/
private lemma hits_pull_equiv {V W : Type*} (G : SimpleGraph V) (e : V ≃ W)
    (G' : SimpleGraph W) (he : ∀ u v, G'.Adj (e u) (e v) ↔ G.Adj u v)
    (T : Finset W) (hT : Hits G' T) :
    Hits G (T.map e.symm.toEmbedding) := by
  intro S hS
  have hS' : MIS G' (S.map e.toEmbedding) := (mis_map_equiv G e G' he S).mp hS
  obtain ⟨w, hwS, hwT⟩ := hT (S.map e.toEmbedding) hS'
  obtain ⟨v, hvS, rfl⟩ := Finset.mem_map.mp hwS
  exact ⟨v, hvS, Finset.mem_map.mpr ⟨e v, hwT, by simp⟩⟩

theorem S07_index_graph :
    ∀ᶠ b : ℕ in atTop, ∃ κ : ℝ, 0 < κ ∧
      ∀ᶠ a : ℕ in atTop, ∃ (H : SimpleGraph (Fin a)) (P : Finset (Fin a)),
        Indep H P ∧ (1-2/(b : ℝ))*(a : ℝ) ≤ (P.card : ℝ) ∧
        (∀ v ∈ P, ∀ x y, x ≠ y → H.Adj v x → H.Adj v y → H.Adj x y) ∧
        (∀ I : Finset (Fin a), Indep H I →
          ((P.filter fun v => ∃ u ∈ I, H.Adj u v).card : ℝ) ≤
            2*(a : ℝ)/(b : ℝ)) ∧
        TauStrict H (κ*(a : ℝ)/(Real.log a)^12) := by
  rw [Filter.eventually_atTop]
  refine ⟨1000, fun b hb => ?_⟩
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt1
  let κ : ℝ := 1 / (8 * (39 * Real.log (b : ℝ)) * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12)
  refine ⟨κ, by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨Nat.ceil (2 * (b : ℝ) ^ 100) + 10, fun a ha => ?_⟩
  have ha10 : 10 ≤ a := by omega
  have ha_ge : 2 * (b : ℝ) ^ 100 ≤ (a : ℝ) := by
    have h1 : (Nat.ceil (2 * (b : ℝ) ^ 100) : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show Nat.ceil (2 * (b : ℝ) ^ 100) ≤ a by omega)
    exact (Nat.le_ceil _).trans h1
  have hb_inv_le_half : 1 / (b : ℝ) ≤ 1 / 2 := by
    rw [one_div_le_one_div hb_pos (by norm_num)]
    exact_mod_cast (show 2 ≤ b by omega)
  set z : ℝ := (1 - 1 / (b : ℝ)) * (a : ℝ)
  have hz_ge_half : (a : ℝ) / 2 ≤ z := by
    simp only [z]; nlinarith
  have hz_le_a : z ≤ (a : ℝ) := by
    simp only [z]
    have : 0 ≤ 1 / (b : ℝ) := by positivity
    nlinarith
  have hz : (b : ℝ) ^ 100 ≤ z := by linarith
  let P := buildForestParams b z hb hz
  let FS := ForestSpec.ofParams P
  obtain ⟨L, hhall⟩ := S06_exists_slotLists P
  have hL16 : ∀ j x, (L j x).card = 16 := fun j => (hhall j).1
  have hm_le_a : (P.m : ℝ) ≤ (a : ℝ) := P.m_le_z.trans hz_le_a
  have h1m2 : (1 - 2 / (b : ℝ)) * (a : ℝ) ≤ (P.m : ℝ) := by
    have hpow10 : 1 / (b : ℝ) ^ 10 ≤ 1 / (b : ℝ) := by
      rw [one_div_le_one_div (by positivity) hb_pos]
      exact le_self_pow₀ hb_gt1.le (by norm_num)
    have hfac : 1 - 2 / (b : ℝ) ≤ (1 - 1 / (b : ℝ) ^ 10) * (1 - 1 / (b : ℝ)) := by
      have hprod : 0 ≤ (1 / (b : ℝ) ^ 10) * (1 / (b : ℝ)) := by positivity
      have hexp : (1 - 1 / (b : ℝ) ^ 10) * (1 - 1 / (b : ℝ)) =
          1 - 1 / (b : ℝ) - 1 / (b : ℝ) ^ 10 + (1 / (b : ℝ) ^ 10) * (1 / (b : ℝ)) := by ring
      have h2b : 2 / (b : ℝ) = 2 * (1 / (b : ℝ)) := by ring
      linarith
    calc (1 - 2 / (b : ℝ)) * (a : ℝ)
        ≤ (1 - 1 / (b : ℝ) ^ 10) * (1 - 1 / (b : ℝ)) * (a : ℝ) :=
          mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg a)
      _ = (1 - 1 / (b : ℝ) ^ 10) * z := by simp only [z]; ring
      _ ≤ (P.m : ℝ) := P.m_ge
  have hm_half : (a : ℝ) / 2 ≤ (P.m : ℝ) := by
    have h2 : 2 / (b : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hb_pos (by norm_num)]
      have : (4 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 4 ≤ b by omega)
      linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) a]
  let n0 : ℕ := Fintype.card (OldVert FS L)
  have hn0_eq : n0 = P.m + P.g := by
    simp only [n0, Fintype.card_sum, Fintype.card_fin, card_guard FS L hL16]
    rfl
  have hn0_le : n0 ≤ a := by
    have h64 : (64 : ℝ) ≤ (b : ℝ) ^ 5 := by
      have : (64 : ℕ) ≤ 1000 ^ 5 := by norm_num
      exact_mod_cast this.trans (Nat.pow_le_pow_left hb 5)
    have hg_le : (P.g : ℝ) ≤ (P.m : ℝ) / (b : ℝ) := by
      calc (P.g : ℝ) ≤ 64 * (P.m : ℝ) / (b : ℝ) ^ 6 := P.g_le
        _ ≤ (b : ℝ) ^ 5 * (P.m : ℝ) / (b : ℝ) ^ 6 := by
            gcongr
        _ = (P.m : ℝ) / (b : ℝ) := by field_simp
    have hsum : (P.m : ℝ) + (P.g : ℝ) ≤ (a : ℝ) := by
      have h1 : (P.m : ℝ) + (P.g : ℝ) ≤ (P.m : ℝ) * (1 + 1 / (b : ℝ)) := by
        rw [mul_add, mul_one, mul_one_div]; linarith
      have h2 : (P.m : ℝ) * (1 + 1 / (b : ℝ)) ≤ z * (1 + 1 / (b : ℝ)) :=
        mul_le_mul_of_nonneg_right P.m_le_z (by positivity)
      have h3 : z * (1 + 1 / (b : ℝ)) ≤ (a : ℝ) := by
        simp only [z]
        have hsq : 0 ≤ (1 / (b : ℝ)) ^ 2 := by positivity
        nlinarith [Nat.cast_nonneg (α := ℝ) a]
      linarith
    have : (n0 : ℝ) ≤ (a : ℝ) := by rw [hn0_eq, Nat.cast_add]; exact hsum
    exact_mod_cast this
  let e : OldVert FS L ≃ Fin n0 := Fintype.equivFin (OldVert FS L)
  let G0 : SimpleGraph (Fin n0) :=
    { Adj := fun x y => (oldGraph FS L).Adj (e.symm x) (e.symm y)
      symm := ⟨fun _ _ h => (oldGraph FS L).adj_comm _ _ |>.mp h⟩
      loopless := ⟨fun x h => (oldGraph FS L).loopless.irrefl _ h⟩ }
  let leaf0 : OldVert FS L := Sum.inl ⟨0, P.m_pos⟩
  let v0 : Fin n0 := e leaf0
  let φ : Fin a → Fin n0 := fun i => if h : i.val < n0 then ⟨i.val, h⟩ else v0
  let emb : Fin n0 → Fin a := fun x => ⟨x.val, lt_of_lt_of_le x.isLt hn0_le⟩
  have hφ_emb : ∀ x : Fin n0, φ (emb x) = x := fun x => by
    simp [φ, emb, x.isLt]
  have hφ_surj : Function.Surjective φ := fun x => ⟨emb x, hφ_emb x⟩
  have hemb_inj : Function.Injective emb := fun x y hxy => by
    apply Fin.ext
    exact congrArg (Fin.val : Fin a → ℕ) hxy
  let H : SimpleGraph (Fin a) := twinGraph G0 φ
  let Pset : Finset (Fin a) := (oldLeaves FS L).image (fun v => emb (e v))
  refine ⟨H, Pset, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. `Pset` is independent in `H`.
  · intro u hu v hv huv
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    have huv' : (oldGraph FS L).Adj u' v' := by
      simpa [H, twinGraph, G0, hφ_emb] using huv
    exact oldGraph_leaves_indep FS L u' hu' v' hv' huv'
  -- 2. `|Pset| ≥ (1 - 2/b) * a`.
  · have hcard : Pset.card = P.m := by
      change ((oldLeaves FS L).image (emb ∘ e)).card = P.m
      rw [Finset.card_image_of_injective _ (hemb_inj.comp e.injective), card_oldLeaves]
      rfl
    rwa [hcard]
  -- 3. Every `v ∈ Pset` has a clique open neighborhood in `H`.
  · intro v hv x y hxy hvx hvy
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨ℓ, rfl⟩ := (mem_oldLeaves_iff FS L v').mp hv'
    have hx' : (oldGraph FS L).Adj (Sum.inl ℓ) (e.symm (φ x)) := by
      simpa [H, twinGraph, G0, hφ_emb] using hvx
    have hy' : (oldGraph FS L).Adj (Sum.inl ℓ) (e.symm (φ y)) := by
      simpa [H, twinGraph, G0, hφ_emb] using hvy
    have hx_ne : φ x ≠ v0 := by
      intro h
      rw [h] at hx'
      simp [v0, leaf0, oldGraph] at hx'
    have hy_ne : φ y ≠ v0 := by
      intro h
      rw [h] at hy'
      simp [v0, leaf0, oldGraph] at hy'
    have hx_lt : x.val < n0 := by
      by_contra hlt
      exact hx_ne (by simp [φ, hlt])
    have hy_lt : y.val < n0 := by
      by_contra hlt
      exact hy_ne (by simp [φ, hlt])
    have hφ_ne : φ x ≠ φ y := by
      intro h
      apply hxy
      ext
      have := congrArg Fin.val h
      simpa [φ, hx_lt, hy_lt] using this
    have hes_ne : e.symm (φ x) ≠ e.symm (φ y) := fun h => hφ_ne (e.symm.injective h)
    exact oldGraph_leaf_nbhd_clique FS L ℓ hes_ne hx' hy'
  -- 4. Any independent set in `H` dominates at most `2 * a / b` vertices of `Pset`.
  · intro I hI
    let f : Fin a → OldVert FS L := fun x => e.symm (φ x)
    let I' : Finset (OldVert FS L) := I.image f
    have hI' : Indep (oldGraph FS L) I' := by
      intro u hu v hv huv
      obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨v0', hv0', rfl⟩ := Finset.mem_image.mp hv
      exact hI u0 hu0 v0' hv0' huv
    have hdom_le :
        (Pset.filter fun v => ∃ u ∈ I, H.Adj u v).card ≤
          ((oldLeaves FS L).filter fun v' => ∃ u' ∈ I', (oldGraph FS L).Adj u' v').card := by
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvP, u, huI, huv⟩
        obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hvP
        have hfv : f (emb (e v')) = v' := by simp [f, hφ_emb]
        refine Finset.mem_filter.mpr ⟨by rw [hfv]; exact hv', f u, Finset.mem_image_of_mem f huI, ?_⟩
        rw [hfv]
        simpa [f, H, twinGraph, G0, hφ_emb] using huv
      · intro v1 hv1 v2 hv2 heq
        obtain ⟨w1, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv1).1
        obtain ⟨w2, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv2).1
        have hw : w1 = w2 := by simpa [f, hφ_emb] using heq
        rw [hw]
    have hcov := oldGraph_any_indep_cover_le FS L I' hI'
    have hcov_r : (((Pset.filter fun v => ∃ u ∈ I, H.Adj u v).card : ℕ) : ℝ) ≤
        ((∑ j ∈ Finset.Icc 1 P.h, P.K j * (b ^ 6) ^ j : ℕ) : ℝ) := by
      exact_mod_cast hdom_le.trans hcov
    calc ((Pset.filter fun v => ∃ u ∈ I, H.Adj u v).card : ℝ)
        ≤ (P.m : ℝ) / (b : ℝ) := hcov_r.trans P.sum_K_mul_D_pow_le_real
      _ ≤ (a : ℝ) / (b : ℝ) := div_le_div_of_nonneg_right hm_le_a hb_pos.le
      _ ≤ 2 * (a : ℝ) / (b : ℝ) := by
          have : (a : ℝ) ≤ 2 * (a : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) a]
          exact div_le_div_of_nonneg_right this hb_pos.le
  -- 5. `TauStrict H (κ * a / (Real.log a)^12)`.
  · refine ((B03_twins_lower G0 H φ hφ_surj (fun _ _ => Iff.rfl)).2.2.1 _).mp ?_
    intro T hT
    have he_adj : ∀ u v : OldVert FS L, G0.Adj (e u) (e v) ↔ (oldGraph FS L).Adj u v := by
      intro u v; simp [G0]
    let T' : Finset (OldVert FS L) := T.map e.symm.toEmbedding
    have hT' : Hits (oldGraph FS L) T' := hits_pull_equiv (oldGraph FS L) e G0 he_adj T hT
    have hpow := oldGraph_hits_pow_le P L hhall T' hT'
    rw [Finset.card_map] at hpow
    exact tau_lower_from_tail hb ha10 P.m_pos hm_le_a hm_half P.h_ge_ten P.h_le_log_m hpow

end

end JSP496
