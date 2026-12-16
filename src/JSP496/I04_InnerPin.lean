module

public import JSP496.I03_InnerProb
public import JSP496.S06_PhaseSeed
public import JSP496.S07_IndexGraph
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/- I04: Asymptotic parameter assembly for the inner two-scale pin graph, combining
   S06 (`phase_seed`), S07 (`index_graph`), G02 (`exists_of_G01`), I01, I02, and I03
   to establish `I04_inner_pin` (`PIN-PROBABILITY.md` §§Installing copies–Probability of hitting). -/

namespace JSP496

open Filter
open scoped BigOperators
open OAI.LeanBlast.SecondKahnKalai

attribute [local instance] Classical.propDecidable

noncomputable section

private theorem pow_div_fac_le_exp {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k / (Nat.factorial k : ℝ) ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx (k + 1)
  have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
  exact (Finset.single_le_sum (f := fun i => x ^ i / (Nat.factorial i : ℝ))
    (fun i _ => by positivity) hmem).trans hsum

private theorem sq_div_two_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / 2 ≤ Real.exp x := by
  simpa [Nat.factorial] using pow_div_fac_le_exp hx 2

private theorem pow_four_div_24_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 4 / 24 ≤ Real.exp x := by
  simpa [Nat.factorial] using pow_div_fac_le_exp hx 4

private theorem two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]

private theorem two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
  calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) two_le_exp_one n
    _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]

private theorem half_le_exp_neg_half : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
  linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]

private theorem half_pow_pow_le_exp (u r : ℕ) :
    ((1 / 2 : ℝ) ^ u) ^ r ≤ Real.exp (-((u : ℝ) * (r : ℝ)) / 2) := by
  rw [← pow_mul]
  calc (1 / 2 : ℝ) ^ (u * r)
      ≤ (Real.exp (-(1 / 2 : ℝ))) ^ (u * r) :=
        pow_le_pow_left₀ (by norm_num) half_le_exp_neg_half (u * r)
    _ = Real.exp (((u * r : ℕ) : ℝ) * (-(1 / 2 : ℝ))) := by rw [← Real.exp_nat_mul]
    _ = Real.exp (-((u : ℝ) * (r : ℝ)) / 2) := by push_cast; ring_nf

private theorem exp_neg_pow_ceil_le {c : ℝ} (hc : 0 ≤ c) (r : ℝ) :
    (Real.exp (-c)) ^ ⌈r⌉₊ ≤ Real.exp (-c * r) := by
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by nlinarith only [hc, Nat.le_ceil r])

private theorem nat_le_two_pow (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

set_option maxHeartbeats 400000 in
/-- Single-scale inner pin assembly at `b = g.b` and fixed `X`, given all explicit finite
    inequalities on the parameters `(g, m, h, gsz, F_lg, Hidx, P, v, κ, η)`. -/
private theorem I04_inner_step {b : ℕ} (hb : 100 ≤ b)
    (g : GridParams) (hgb : g.b = b) (hgL : g.L = b ^ 2) (hgt_pos : 0 < g.t)
    {X v κ η : ℝ} (hX_pos : 0 < X) (hv_eq : v = Real.log (Real.log X))
    (hv_ge : 24 ≤ v) (hκ : 0 < κ) (_hη : 0 < η)
    {m h gsz nF : ℕ} (F_lg : LeafGuard b nF)
    (hm_lo : (1 - 1 / (b : ℝ) ^ 10) * (X / (g.M : ℝ)) ≤ (m : ℝ))
    (hm_hi : (m : ℝ) ≤ X / (g.M : ℝ))
    (_hh_hi : (h : ℝ) ≤ Real.log (m : ℝ))
    (hg_lo : 16 * (m : ℝ) / (b : ℝ) ^ 6 ≤ (gsz : ℝ))
    (hg_hi : (gsz : ℝ) ≤ 64 * (m : ℝ) / (b : ℝ) ^ 6)
    (hF_lc : ∀ j, (F_lg.leafColor j).card = m)
    (hF_gc : ∀ j, (F_lg.guardColor j).card = gsz)
    (hF_val : F_lg.Valid) (hF_cov : F_lg.CoverBound (2 * (m : ℝ)))
    (hF_hit : hitWeight F_lg.graph (1 / (b : ℝ) ^ 40) ≤
      Real.exp (-(m : ℝ) / ((b : ℝ) ^ 30 * ((h : ℝ) + 2) ^ 12)))
    (Hidx : SimpleGraph (Fin g.numBlocks)) (P : Finset (Fin g.numBlocks))
    (hPcard : (1 - 2 / (b : ℝ)) * (g.numBlocks : ℝ) ≤ (P.card : ℝ))
    (hPclique : ∀ u ∈ P, ∀ x y, x ≠ y → Hidx.Adj u x → Hidx.Adj u y → Hidx.Adj x y)
    (hPcov : ∀ J : Finset (Fin g.numBlocks), Indep Hidx J →
      ((P.filter fun u => ∃ s ∈ J, Hidx.Adj s u).card : ℝ) ≤
        2 * (g.numBlocks : ℝ) / (b : ℝ))
    (hTau : TauStrict Hidx (κ * (g.numBlocks : ℝ) / (Real.log (g.numBlocks : ℝ)) ^ 12))
    (hm_big1 : (2 : ℝ) * (b : ℝ) ^ 46 * Real.log (4 * (b : ℝ)) ≤ (m : ℝ))
    (hm_big2 : 2 * (b : ℝ) ^ 30 * ((h : ℝ) + 2) ^ 12 ≤ (m : ℝ))
    (hm_t : 2 * (b : ℝ) ^ 6 * (g.t : ℝ) ≤ (m : ℝ))
    (ht_h : 32 * (b : ℝ) ^ 30 * ((h : ℝ) + 2) ^ 12 ≤ (g.t : ℝ))
    (hloga_pos : 0 < Real.log (g.numBlocks : ℝ))
    (hκ_loga : κ ≤ (Real.log (g.numBlocks : ℝ)) ^ 12)
    (hmD : 128 * (b : ℝ) ^ 46 * η * X / v ^ 36 ≤
      (m : ℝ) * (κ * (g.numBlocks : ℝ) / (Real.log (g.numBlocks : ℝ)) ^ 12))
    (hpref : 2 + 2 * (g.t : ℝ) * (g.M : ℝ) ≤ η * X / v ^ 36) :
    ∃ (n A : ℕ) (F : LeafGuard b n),
      F.Valid ∧ F.leaves.card = A ∧
      (1 - 1 / (b : ℝ) ^ 10) * (b : ℝ) * X ≤ (A : ℝ) ∧
      (A : ℝ) ≤ (b : ℝ) * X ∧
      (∀ j, (F.leafColor j).card * b = A ∧
        (1 / (b : ℝ) ^ 6) * X ≤ ((F.leafColor j).card : ℝ) ∧
        (1 / (b : ℝ) ^ 6) * X ≤ ((F.guardColor j).card : ℝ) ∧
        ((F.guardColor j).card : ℝ) ≤ 66 * X / (b : ℝ) ^ 4) ∧
      F.CoverBound (16 * (A : ℝ) / (b : ℝ)) ∧
      hitWeight F.graph ((1 / (b : ℝ) ^ 40) / 16) ≤
        Real.exp (-η * X / (Real.log (Real.log X)) ^ 36) := by
  subst hgb
  subst hv_eq
  set v := Real.log (Real.log X)
  have hbR : (100 : ℝ) ≤ (g.b : ℝ) := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < (g.b : ℝ) := by linarith
  have hb1 : (1 : ℝ) ≤ (g.b : ℝ) := by linarith
  have hv_pos : 0 < v := by linarith
  have hM_pos : 0 < g.M := g.M_pos
  have hMR : (0 : ℝ) < (g.M : ℝ) := Nat.cast_pos.mpr hM_pos
  have htR : (0 : ℝ) < (g.t : ℝ) := Nat.cast_pos.mpr hgt_pos
  have ha_pos : 0 < g.numBlocks := g.numBlocks_pos hgt_pos
  have haR : (0 : ℝ) < (g.numBlocks : ℝ) := Nat.cast_pos.mpr ha_pos
  have ha_le_M : (g.numBlocks : ℝ) ≤ (g.M : ℝ) := by
    let p0 : Fin g.t := ⟨0, hgt_pos⟩
    rw [← g.card_blocks p0, ← g.card_Pt]
    exact_mod_cast Finset.card_le_univ (g.blocks p0)
  have ha_le_M_nat : g.numBlocks ≤ g.M := by exact_mod_cast ha_le_M
  -- Basic lower bounds on `m`, `gsz`, `w`, `Da`
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by
    have : (0 : ℝ) < 2 * (g.b : ℝ) ^ 6 * (g.t : ℝ) := by positivity
    linarith
  have hm_pos : 0 < m := by exact_mod_cast hmR_pos
  have hgszR_pos : (0 : ℝ) < (gsz : ℝ) := by
    have : (0 : ℝ) < 16 * (m : ℝ) / (g.b : ℝ) ^ 6 := by positivity
    linarith
  have hgsz_pos : 0 < gsz := by exact_mod_cast hgszR_pos
  have hgsz_le_m : (gsz : ℝ) ≤ (m : ℝ) := by
    have hb6 : (64 : ℝ) ≤ (g.b : ℝ) ^ 6 := by
      calc (64 : ℝ) ≤ (g.b : ℝ) ^ 1 := by linarith only [hbR]
        _ ≤ (g.b : ℝ) ^ 6 := pow_le_pow_right₀ hb1 (by norm_num)
    have h1 : 64 * (m : ℝ) / (g.b : ℝ) ^ 6 ≤ (m : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [hb6, hmR_pos]
    linarith
  have hmM_hi : (m : ℝ) * (g.M : ℝ) ≤ X := (le_div_iff₀ hMR).mp hm_hi
  have hmM_lo : (1 - 1 / (g.b : ℝ) ^ 10) * X ≤ (m : ℝ) * (g.M : ℝ) := by
    have h := (div_le_iff₀ hMR).mp (by
      calc (1 - 1 / (g.b : ℝ) ^ 10) * X / (g.M : ℝ)
          = (1 - 1 / (g.b : ℝ) ^ 10) * (X / (g.M : ℝ)) := by ring
        _ ≤ (m : ℝ) := hm_lo)
    linarith
  have hb10 : (2 : ℝ) ≤ (g.b : ℝ) ^ 10 := by
    calc (2 : ℝ) ≤ (g.b : ℝ) ^ 1 := by linarith
      _ ≤ (g.b : ℝ) ^ 10 := pow_le_pow_right₀ hb1 (by norm_num)
  have hmM_half : X / 2 ≤ (m : ℝ) * (g.M : ℝ) := by
    have hinv : 1 / (g.b : ℝ) ^ 10 ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hb10
    nlinarith only [hmM_lo, hinv, hX_pos]
  let w : ℕ := ⌊(m : ℝ) / ((g.b : ℝ) ^ 6 * (g.t : ℝ))⌋₊
  have hw_ratio : (2 : ℝ) ≤ (m : ℝ) / ((g.b : ℝ) ^ 6 * (g.t : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hw_le : (w : ℝ) ≤ (m : ℝ) / ((g.b : ℝ) ^ 6 * (g.t : ℝ)) :=
    Nat.floor_le (by positivity)
  have hw_ge : (m : ℝ) / (2 * (g.b : ℝ) ^ 6 * (g.t : ℝ)) ≤ (w : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((m : ℝ) / ((g.b : ℝ) ^ 6 * (g.t : ℝ)))
    change (m : ℝ) / ((g.b : ℝ) ^ 6 * (g.t : ℝ)) < (w : ℝ) + 1 at hlt
    have hhalf : (m : ℝ) / (2 * (g.b : ℝ) ^ 6 * (g.t : ℝ)) =
        ((m : ℝ) / ((g.b : ℝ) ^ 6 * (g.t : ℝ))) / 2 := by ring
    linarith
  have hwt_ge : (m : ℝ) / (2 * (g.b : ℝ) ^ 6) ≤ (w : ℝ) * (g.t : ℝ) := by
    have := mul_le_mul_of_nonneg_right hw_ge htR.le
    calc (m : ℝ) / (2 * (g.b : ℝ) ^ 6)
        = (m : ℝ) / (2 * (g.b : ℝ) ^ 6 * (g.t : ℝ)) * (g.t : ℝ) := by field_simp
      _ ≤ (w : ℝ) * (g.t : ℝ) := this
  have hwt_le : (g.t : ℝ) * (w : ℝ) ≤ (m : ℝ) / (g.b : ℝ) ^ 6 := by
    have := mul_le_mul_of_nonneg_right hw_le htR.le
    calc (g.t : ℝ) * (w : ℝ) = (w : ℝ) * (g.t : ℝ) := mul_comm _ _
      _ ≤ (m : ℝ) / ((g.b : ℝ) ^ 6 * (g.t : ℝ)) * (g.t : ℝ) := this
      _ = (m : ℝ) / (g.b : ℝ) ^ 6 := by field_simp
  -- Convert `F_lg` to a `ValidLocalGraph` on `LocalVertex g.b m (fun _ => gsz)`.
  obtain ⟨Floc, hFloc_val, hFloc_cov, hFloc_hit⟩ :=
    leafGuard_to_local (gc := fun _ => gsz) F_lg hF_val hF_lc hF_gc hF_cov
  obtain ⟨idx⟩ := exists_blockIndex g
  set p : ℝ := 1 / (g.b : ℝ) ^ 40
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ hb1
  have hbp : (g.b : ℝ) * (p / 16) ≤ 1 / 2 := by
    have hb40 : (g.b : ℝ) ≤ (g.b : ℝ) ^ 40 := by
      simpa using pow_le_pow_right₀ hb1 (show 1 ≤ 40 by norm_num)
    have hp_le_inv : (g.b : ℝ) * p ≤ 1 := by
      rw [show (g.b : ℝ) * p = (g.b : ℝ) / (g.b : ℝ) ^ 40 by ring, div_le_one (by positivity)]
      exact hb40
    linarith
  -- Check `htail` and `qH`
  have hgsz_p0 : (m : ℝ) / (g.b : ℝ) ^ 46 ≤ (gsz : ℝ) * (p / 16) := by
    calc (m : ℝ) / (g.b : ℝ) ^ 46
        = (16 * (m : ℝ) / (g.b : ℝ) ^ 6) * (p / 16) := by simp only [p]; ring
      _ ≤ (gsz : ℝ) * (p / 16) := mul_le_mul_of_nonneg_right hg_lo (by positivity)
  have h4b_pos : (0 : ℝ) < 4 * (g.b : ℝ) := by positivity
  have htail : (g.b : ℝ) * Real.exp (-((m : ℝ) * p) / 8) +
      (g.b : ℝ) * Real.exp (-((gsz : ℝ) * p) / 8) ≤ 1 / 2 := by
    have h1 : Real.exp (-((m : ℝ) * p) / 8) ≤ Real.exp (-((gsz : ℝ) * p) / 8) :=
      Real.exp_le_exp.mpr (by nlinarith only [hgsz_le_m, hp0])
    have h2 : Real.log (4 * (g.b : ℝ)) ≤ (gsz : ℝ) * p / 8 := by
      have ha : (m : ℝ) / (g.b : ℝ) ^ 46 ≤ (gsz : ℝ) * p / 8 := by
        have : (0 : ℝ) ≤ (gsz : ℝ) * p := by positivity
        linarith only [hgsz_p0, this]
      have hb' : Real.log (4 * (g.b : ℝ)) ≤ (m : ℝ) / (g.b : ℝ) ^ 46 := by
        rw [le_div_iff₀ (by positivity)]
        have hln : 0 ≤ Real.log (4 * (g.b : ℝ)) := Real.log_nonneg (by linarith only [hbR])
        nlinarith only [hm_big1, hln, show (0 : ℝ) ≤ (g.b : ℝ) ^ 46 by positivity]
      linarith
    have h3 : Real.exp (-((gsz : ℝ) * p) / 8) ≤ 1 / (4 * (g.b : ℝ)) := by
      calc Real.exp (-((gsz : ℝ) * p) / 8)
          ≤ Real.exp (-Real.log (4 * (g.b : ℝ))) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (Real.log (4 * (g.b : ℝ))))⁻¹ := Real.exp_neg _
        _ = 1 / (4 * (g.b : ℝ)) := by rw [Real.exp_log h4b_pos, one_div]
    calc (g.b : ℝ) * Real.exp (-((m : ℝ) * p) / 8) +
            (g.b : ℝ) * Real.exp (-((gsz : ℝ) * p) / 8)
        ≤ 2 * (g.b : ℝ) * Real.exp (-((gsz : ℝ) * p) / 8) := by nlinarith only [h1, hb_pos]
      _ ≤ 2 * (g.b : ℝ) * (1 / (4 * (g.b : ℝ))) := by nlinarith only [h3, hb_pos]
      _ = 1 / 2 := by field_simp; norm_num
  set qH : ℝ := Real.exp (-(m : ℝ) / (2 * (g.b : ℝ) ^ 46))
  have hqH : (g.b : ℝ) * Real.exp (-((m : ℝ) * (p / 16))) +
      (g.b : ℝ) * Real.exp (-((gsz : ℝ) * (p / 16))) ≤ qH := by
    have h1 : Real.exp (-((m : ℝ) * (p / 16))) ≤ Real.exp (-((gsz : ℝ) * (p / 16))) :=
      Real.exp_le_exp.mpr (by nlinarith only [hgsz_le_m, hp0])
    have h2 : 2 * (g.b : ℝ) ≤ Real.exp ((m : ℝ) / (2 * (g.b : ℝ) ^ 46)) := by
      calc 2 * (g.b : ℝ) ≤ 4 * (g.b : ℝ) := by linarith
        _ = Real.exp (Real.log (4 * (g.b : ℝ))) := (Real.exp_log h4b_pos).symm
        _ ≤ Real.exp ((m : ℝ) / (2 * (g.b : ℝ) ^ 46)) := by
            apply Real.exp_le_exp.mpr
            rw [le_div_iff₀ (by positivity)]; linarith
    have h3 : Real.exp (-((gsz : ℝ) * (p / 16))) ≤ Real.exp (-(m : ℝ) / (g.b : ℝ) ^ 46) :=
      Real.exp_le_exp.mpr (by linarith only [hgsz_p0, show -(m : ℝ) / (g.b : ℝ) ^ 46 = -((m : ℝ) / (g.b : ℝ) ^ 46) by ring])
    calc (g.b : ℝ) * Real.exp (-((m : ℝ) * (p / 16))) +
            (g.b : ℝ) * Real.exp (-((gsz : ℝ) * (p / 16)))
        ≤ (2 * (g.b : ℝ)) * Real.exp (-(m : ℝ) / (g.b : ℝ) ^ 46) := by nlinarith only [h1, h3, hb_pos]
      _ ≤ Real.exp ((m : ℝ) / (2 * (g.b : ℝ) ^ 46)) * Real.exp (-(m : ℝ) / (g.b : ℝ) ^ 46) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = qH := by rw [← Real.exp_add]; congr 1; ring
  set qF : ℝ := Real.exp (-(m : ℝ) / ((g.b : ℝ) ^ 30 * ((h : ℝ) + 2) ^ 12))
  have hqF : bernoulliProbability p (Hits Floc) ≤ qF := by
    rw [hFloc_hit p]; exact hF_hit
  set Da : ℝ := κ * (g.numBlocks : ℝ) / (Real.log (g.numBlocks : ℝ)) ^ 12
  have hDa_pos : 0 < Da := by positivity
  -- Apply I03 to fix `π`
  obtain ⟨π, hπ⟩ := I03_exists_perm_hit_le (w := w) hgt_pos hm_pos hgsz_pos hFloc_val idx Hidx
    hDa_pos hTau hp0 hp1 hbp hqH hqF htail
  -- Package into `LeafGuard g.b N` via I01 + I02
  have hcov : ∀ I : Finset (InnerVertex g m gsz w), Indep (innerGraph (w := w) Floc π idx Hidx) I →
      (∀ u ∈ I, ¬ u.isLeaf) →
      ((Finset.univ.filter fun u : InnerVertex g m gsz w =>
          u.isLeaf ∧ ∃ s ∈ I, (innerGraph (w := w) Floc π idx Hidx).Adj s u).card : ℝ) ≤
        16 * (m : ℝ) * (g.M : ℝ) := fun I hI hInl =>
    I02_inner_cover_bound hFloc_val hFloc_cov π idx Hidx P hPcard hPclique hPcov I hI hInl
  obtain ⟨LG, hLG_val, hLG_leaves, hLG_cols, hLG_cov, hLG_hit⟩ :=
    innerGraph_to_leafGuard hFloc_val π idx Hidx hcov
  refine ⟨Fintype.card (InnerVertex g m gsz w), g.b * (m * g.M), LG, hLG_val, hLG_leaves,
    ?_, ?_, ?_, ?_, ?_⟩
  · push_cast; nlinarith only [hmM_lo, hb_pos]
  · push_cast; nlinarith only [hmM_hi, hb_pos]
  · intro j
    obtain ⟨hlj, hgj⟩ := hLG_cols j
    refine ⟨by rw [hlj]; ring, ?_, ?_, ?_⟩
    · rw [hlj]; push_cast
      have hb6 : (2 : ℝ) ≤ (g.b : ℝ) ^ 6 := by
        calc (2 : ℝ) ≤ (g.b : ℝ) ^ 1 := by linarith
          _ ≤ (g.b : ℝ) ^ 6 := pow_le_pow_right₀ hb1 (by norm_num)
      have : 1 / (g.b : ℝ) ^ 6 ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hb6
      nlinarith only [hmM_half, this, hX_pos]
    · rw [hgj]; push_cast; rw [hgL]; push_cast
      have h1 : 16 * ((m : ℝ) * (g.M : ℝ)) / (g.b : ℝ) ^ 4 ≤
          (g.b : ℝ) ^ 2 * (g.M : ℝ) * (gsz : ℝ) := by
        calc 16 * ((m : ℝ) * (g.M : ℝ)) / (g.b : ℝ) ^ 4
            = (g.b : ℝ) ^ 2 * (g.M : ℝ) * (16 * (m : ℝ) / (g.b : ℝ) ^ 6) := by field_simp
          _ ≤ (g.b : ℝ) ^ 2 * (g.M : ℝ) * (gsz : ℝ) :=
              mul_le_mul_of_nonneg_left hg_lo (by positivity)
      have h2 : (1 / (g.b : ℝ) ^ 6) * X ≤ 8 * X / (g.b : ℝ) ^ 4 := by
        rw [show (1 / (g.b : ℝ) ^ 6) * X = X / (g.b : ℝ) ^ 6 by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hb2 : (1 : ℝ) ≤ 8 * (g.b : ℝ) ^ 2 := by nlinarith only [hbR]
        nlinarith only [hb2, show (0 : ℝ) ≤ X * (g.b : ℝ) ^ 4 by positivity,
          show 8 * X * (g.b : ℝ) ^ 6 = (8 * (g.b : ℝ) ^ 2) * (X * (g.b : ℝ) ^ 4) by ring]
      have h3 : 8 * X / (g.b : ℝ) ^ 4 ≤ 16 * ((m : ℝ) * (g.M : ℝ)) / (g.b : ℝ) ^ 4 := by
        apply div_le_div_of_nonneg_right _ (by positivity); linarith
      have h4 : (0 : ℝ) ≤ 2 * (g.t : ℝ) * (g.numBlocks : ℝ) * (w : ℝ) := by positivity
      linarith
    · rw [hgj]; push_cast; rw [hgL]; push_cast
      have h1 : (g.b : ℝ) ^ 2 * (g.M : ℝ) * (gsz : ℝ) ≤
          64 * ((m : ℝ) * (g.M : ℝ)) / (g.b : ℝ) ^ 4 := by
        calc (g.b : ℝ) ^ 2 * (g.M : ℝ) * (gsz : ℝ)
            ≤ (g.b : ℝ) ^ 2 * (g.M : ℝ) * (64 * (m : ℝ) / (g.b : ℝ) ^ 6) :=
              mul_le_mul_of_nonneg_left hg_hi (by positivity)
          _ = 64 * ((m : ℝ) * (g.M : ℝ)) / (g.b : ℝ) ^ 4 := by field_simp
      have h2 : 2 * (g.t : ℝ) * (g.numBlocks : ℝ) * (w : ℝ) ≤
          2 * ((m : ℝ) * (g.M : ℝ)) / (g.b : ℝ) ^ 4 := by
        calc 2 * (g.t : ℝ) * (g.numBlocks : ℝ) * (w : ℝ)
            = 2 * (g.numBlocks : ℝ) * ((g.t : ℝ) * (w : ℝ)) := by ring
          _ ≤ 2 * (g.M : ℝ) * ((m : ℝ) / (g.b : ℝ) ^ 6) := mul_le_mul (by linarith only [ha_le_M]) hwt_le (by positivity) (by positivity)
          _ = 2 * ((m : ℝ) * (g.M : ℝ)) / (g.b : ℝ) ^ 6 := by ring
          _ ≤ 2 * ((m : ℝ) * (g.M : ℝ)) / (g.b : ℝ) ^ 4 := by
              apply div_le_div_of_nonneg_left (by positivity) (by positivity)
              exact pow_le_pow_right₀ hb1 (by norm_num)
      have h3 : 66 * ((m : ℝ) * (g.M : ℝ)) / (g.b : ℝ) ^ 4 ≤ 66 * X / (g.b : ℝ) ^ 4 :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith [show 64 * ((m : ℝ) * (g.M : ℝ)) / (g.b : ℝ) ^ 4 +
          2 * ((m : ℝ) * (g.M : ℝ)) / (g.b : ℝ) ^ 4 =
          66 * ((m : ℝ) * (g.M : ℝ)) / (g.b : ℝ) ^ 4 by ring]
  · convert hLG_cov using 1
    push_cast; field_simp
  · -- Bound the 4 bad-event terms
    rw [hLG_hit (p / 16)]
    refine hπ.trans ?_
    set E : ℝ := (m : ℝ) * Da / (64 * (g.b : ℝ) ^ 46)
    have hE_ge : 2 * η * X / v ^ 36 ≤ E := by
      rw [show E = (m : ℝ) * Da / (64 * (g.b : ℝ) ^ 46) by rfl,
        le_div_iff₀ (by positivity)]
      linarith [show 2 * η * X / v ^ 36 * (64 * (g.b : ℝ) ^ 46) =
        128 * (g.b : ℝ) ^ 46 * η * X / v ^ 36 by ring]
    have hE_nn : 0 ≤ E := by positivity
    have hpref_common : (g.t : ℝ) * (2 : ℝ) ^ g.numBlocks ≤ Real.exp (2 * (g.t : ℝ) * (g.M : ℝ)) ∧
        (2 : ℝ) ^ (g.t * g.numBlocks) ≤ Real.exp (2 * (g.t : ℝ) * (g.M : ℝ)) ∧
        (2 : ℝ) ^ g.t ≤ Real.exp (2 * (g.t : ℝ) * (g.M : ℝ)) := by
      have hta_le : g.t * g.numBlocks ≤ g.t * g.M := Nat.mul_le_mul_left g.t ha_le_M_nat
      have hta2 : g.t * g.numBlocks ≤ 2 * g.t * g.M := by rw [mul_assoc]; exact hta_le.trans (by omega)
      have h1 : g.t + g.numBlocks ≤ 2 * g.t * g.M := by
        have : g.t ≤ g.t * g.M := Nat.le_mul_of_pos_right g.t hM_pos
        have : g.numBlocks ≤ g.t * g.M :=
          ha_le_M_nat.trans (Nat.le_mul_of_pos_left g.M hgt_pos)
        rw [mul_assoc]; omega
      have h2 : g.t ≤ 2 * g.t * g.M := by
        have : g.t ≤ g.t * g.M := Nat.le_mul_of_pos_right g.t hM_pos
        rw [mul_assoc]; omega
      have hpow : ∀ k : ℕ, k ≤ 2 * g.t * g.M → (2 : ℝ) ^ k ≤ Real.exp (2 * (g.t : ℝ) * (g.M : ℝ)) := by
        intro k hk
        calc (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 * g.t * g.M) := pow_le_pow_right₀ (by norm_num) hk
          _ ≤ Real.exp ((2 * g.t * g.M : ℕ) : ℝ) := two_pow_le_exp _
          _ = Real.exp (2 * (g.t : ℝ) * (g.M : ℝ)) := by push_cast; rfl
      refine ⟨?_, hpow _ hta2, hpow _ h2⟩
      calc (g.t : ℝ) * (2 : ℝ) ^ g.numBlocks
          ≤ (2 : ℝ) ^ g.t * (2 : ℝ) ^ g.numBlocks :=
            mul_le_mul_of_nonneg_right (nat_le_two_pow g.t) (by positivity)
        _ = (2 : ℝ) ^ (g.t + g.numBlocks) := (pow_add 2 g.t g.numBlocks).symm
        _ ≤ Real.exp (2 * (g.t : ℝ) * (g.M : ℝ)) := hpow _ h1
    have ht1 : qH ^ ⌈Da / 4⌉₊ ≤ Real.exp (-E) := by
      have h1 := exp_neg_pow_ceil_le (c := (m : ℝ) / (2 * (g.b : ℝ) ^ 46)) (by positivity) (Da / 4)
      have hq : qH = Real.exp (-((m : ℝ) / (2 * (g.b : ℝ) ^ 46))) := by simp only [qH]; ring_nf
      rw [hq]
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      have : 0 ≤ (m : ℝ) * Da / (g.b : ℝ) ^ 46 := by positivity
      linarith [show -((m : ℝ) / (2 * (g.b : ℝ) ^ 46)) * (Da / 4) =
          -(1 / 8 : ℝ) * ((m : ℝ) * Da / (g.b : ℝ) ^ 46) by ring,
        show -E = -(1 / 64 : ℝ) * ((m : ℝ) * Da / (g.b : ℝ) ^ 46) by ring]
    have ht2 : ((1 / 2 : ℝ) ^ w) ^ ⌈(g.t : ℝ) * Da / 16⌉₊ ≤ Real.exp (-E) := by
      refine (half_pow_pow_le_exp w _).trans (Real.exp_le_exp.mpr ?_)
      have hce := Nat.le_ceil ((g.t : ℝ) * Da / 16)
      have hb40 : (1 : ℝ) ≤ (g.b : ℝ) ^ 40 := one_le_pow₀ hb1
      have hmd : (m : ℝ) * Da / (64 * (g.b : ℝ) ^ 46) ≤ (m : ℝ) * Da / (64 * (g.b : ℝ) ^ 6) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by linarith only [pow_le_pow_right₀ hb1 (show 6 ≤ 46 by norm_num)])
      have hwtD : (m : ℝ) * Da / (64 * (g.b : ℝ) ^ 6) ≤
          (w : ℝ) * ((⌈(g.t : ℝ) * Da / 16⌉₊ : ℕ) : ℝ) / 2 := by
        have h1 : (m : ℝ) / (2 * (g.b : ℝ) ^ 6) * Da / 32 ≤
            (w : ℝ) * (g.t : ℝ) * Da / 32 := by nlinarith only [hwt_ge, hDa_pos]
        have h2 : (w : ℝ) * (g.t : ℝ) * Da / 32 =
            (w : ℝ) * ((g.t : ℝ) * Da / 16) / 2 := by ring
        have h3 : (w : ℝ) * ((g.t : ℝ) * Da / 16) / 2 ≤
            (w : ℝ) * ((⌈(g.t : ℝ) * Da / 16⌉₊ : ℕ) : ℝ) / 2 := by nlinarith only [hce, Nat.cast_nonneg (α := ℝ) w]
        linarith [show (m : ℝ) * Da / (64 * (g.b : ℝ) ^ 6) =
          (m : ℝ) / (2 * (g.b : ℝ) ^ 6) * Da / 32 by ring]
      linarith
    have ht3 : ((1 / 2 : ℝ) ^ (g.numBlocks * w)) ^ ⌈(g.t : ℝ) / 4⌉₊ ≤ Real.exp (-E) := by
      refine (half_pow_pow_le_exp (g.numBlocks * w) _).trans (Real.exp_le_exp.mpr ?_)
      have hce := Nat.le_ceil ((g.t : ℝ) / 4)
      have hDa_le_a : Da ≤ (g.numBlocks : ℝ) := by
        rw [show Da = κ * (g.numBlocks : ℝ) / (Real.log (g.numBlocks : ℝ)) ^ 12 by rfl,
          div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left hκ_loga haR.le |> fun h => by linarith only [h]
      have h1 : (m : ℝ) * Da / (16 * (g.b : ℝ) ^ 6) ≤
          ((g.numBlocks * w : ℕ) : ℝ) * ((⌈(g.t : ℝ) / 4⌉₊ : ℕ) : ℝ) / 2 := by
        push_cast
        have ha : (m : ℝ) / (2 * (g.b : ℝ) ^ 6) * Da / 8 ≤
            (g.numBlocks : ℝ) * ((w : ℝ) * (g.t : ℝ)) / 8 := by
          have hm' := mul_le_mul hwt_ge hDa_le_a hDa_pos.le (by positivity)
          linarith only [hm']
        have hb' : (g.numBlocks : ℝ) * (w : ℝ) * ((g.t : ℝ) / 4) / 2 ≤
            (g.numBlocks : ℝ) * (w : ℝ) * ((⌈(g.t : ℝ) / 4⌉₊ : ℕ) : ℝ) / 2 := by nlinarith only [hce, show (0 : ℝ) ≤ (g.numBlocks : ℝ) * (w : ℝ) by positivity]
        linarith [show (m : ℝ) * Da / (16 * (g.b : ℝ) ^ 6) =
          (m : ℝ) / (2 * (g.b : ℝ) ^ 6) * Da / 8 by ring]
      have h2 : E ≤ (m : ℝ) * Da / (16 * (g.b : ℝ) ^ 6) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by
          have hp := pow_le_pow_right₀ hb1 (show 6 ≤ 46 by norm_num)
          have hnn : (0 : ℝ) ≤ (g.b : ℝ) ^ 6 := by positivity
          linarith only [hp, hnn])
      linarith
    have ht4 : (2 * qF) ^ ⌈(g.t : ℝ) * Da / 16⌉₊ ≤ Real.exp (-E) := by
      set D : ℝ := (g.b : ℝ) ^ 30 * ((h : ℝ) + 2) ^ 12
      have hD_pos : 0 < D := by positivity
      have h2qF : 2 * qF ≤ Real.exp (-((m : ℝ) / (2 * D))) := by
        have h2le : (2 : ℝ) ≤ Real.exp ((m : ℝ) / (2 * D)) :=
          two_le_exp_one.trans (Real.exp_le_exp.mpr (by rw [le_div_iff₀ (by positivity)]; linarith))
        calc 2 * qF ≤ Real.exp ((m : ℝ) / (2 * D)) * Real.exp (-(m : ℝ) / D) :=
              mul_le_mul_of_nonneg_right h2le (Real.exp_pos _).le
          _ = Real.exp (-((m : ℝ) / (2 * D))) := by rw [← Real.exp_add]; congr 1; ring
      have hpow := pow_le_pow_left₀ (by positivity) h2qF ⌈(g.t : ℝ) * Da / 16⌉₊
      refine hpow.trans ((exp_neg_pow_ceil_le (by positivity) _).trans (Real.exp_le_exp.mpr ?_))
      have hratio : (m : ℝ) * Da ≤ (m : ℝ) * (g.t : ℝ) * Da / (32 * D) := by
        rw [le_div_iff₀ (by positivity)]
        have ht_h' : 32 * D ≤ (g.t : ℝ) := by dsimp only [D]; rwa [← mul_assoc]
        have hmul := mul_le_mul_of_nonneg_left ht_h' (show (0 : ℝ) ≤ (m : ℝ) * Da by positivity)
        linarith only [hmul]
      have hEle : E ≤ (m : ℝ) * Da := by
        rw [show E = (m : ℝ) * Da / (64 * (g.b : ℝ) ^ 46) by rfl, div_le_iff₀ (by positivity)]
        have h1b : (1 : ℝ) ≤ (g.b : ℝ) ^ 46 := one_le_pow₀ hb1
        have hmd : (0 : ℝ) ≤ (m : ℝ) * Da := by positivity
        nlinarith only [h1b, hmd]
      have heq' : -((m : ℝ) / (2 * D)) * ((g.t : ℝ) * Da / 16) =
        -((m : ℝ) * (g.t : ℝ) * Da / (32 * D)) := by ring
      linarith only [hratio, hEle, heq']
    set P0 := Real.exp (2 * (g.t : ℝ) * (g.M : ℝ))
    have hP0_nn : 0 ≤ P0 := (Real.exp_pos _).le
    have h4exp : (4 : ℝ) ≤ Real.exp 2 := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ Real.exp (2 : ℕ) := two_pow_le_exp 2
        _ = Real.exp 2 := by norm_num
    calc (g.t : ℝ) * (2 : ℝ) ^ g.numBlocks * qH ^ ⌈Da / 4⌉₊ +
          (2 : ℝ) ^ (g.t * g.numBlocks) * ((1 / 2 : ℝ) ^ w) ^ ⌈(g.t : ℝ) * Da / 16⌉₊ +
          (2 : ℝ) ^ g.t * ((1 / 2 : ℝ) ^ (g.numBlocks * w)) ^ ⌈(g.t : ℝ) / 4⌉₊ +
          (2 : ℝ) ^ (g.t * g.numBlocks) * (2 * qF) ^ ⌈(g.t : ℝ) * Da / 16⌉₊
        ≤ P0 * Real.exp (-E) + P0 * Real.exp (-E) + P0 * Real.exp (-E) + P0 * Real.exp (-E) := by
          refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
          · exact mul_le_mul hpref_common.1 ht1 (by positivity) hP0_nn
          · exact mul_le_mul hpref_common.2.1 ht2 (by positivity) hP0_nn
          · exact mul_le_mul hpref_common.2.2 ht3 (by positivity) hP0_nn
          · exact mul_le_mul hpref_common.2.1 ht4 (by positivity) hP0_nn
      _ = 4 * (P0 * Real.exp (-E)) := by ring
      _ ≤ Real.exp 2 * (Real.exp (2 * (g.t : ℝ) * (g.M : ℝ)) * Real.exp (-E)) :=
          mul_le_mul_of_nonneg_right h4exp (by positivity)
      _ = Real.exp (2 + 2 * (g.t : ℝ) * (g.M : ℝ) - E) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-η * X / v ^ 36) := by
          apply Real.exp_le_exp.mpr
          linarith only [hpref, hE_ge, show -η * X / v ^ 36 = -(η * X / v ^ 36) by ring,
            show 2 * η * X / v ^ 36 = 2 * (η * X / v ^ 36) by ring]

set_option maxHeartbeats 400000 in
/-- **I04 (Inner pin lemma, parameterized on S06 and S07):**
    Produces the all-orders two-scale `LeafGuard` family `F_X` with hitting probability
    `≤ exp (-η * X / (log log X)^36)` at constant rate `p₀ = 1 / (16 * b^40)`. -/
theorem I04_inner_pin_of_seed
    (hS06 : ∀ᶠ b : ℕ in atTop, ∀ z : ℝ, (b : ℝ) ^ 100 ≤ z →
      ∃ (m h g n : ℕ) (F : LeafGuard b n),
        (1 - 1 / (b : ℝ) ^ 10) * z ≤ (m : ℝ) ∧ (m : ℝ) ≤ z ∧
        10 ≤ h ∧ (h : ℝ) ≤ Real.log (m : ℝ) ∧
        16 * (m : ℝ) / (b : ℝ) ^ 6 ≤ (g : ℝ) ∧
        (g : ℝ) ≤ 64 * (m : ℝ) / (b : ℝ) ^ 6 ∧
        F.leaves.card = b * m ∧
        (∀ j, (F.leafColor j).card = m ∧ (F.guardColor j).card = g) ∧
        F.Valid ∧ F.CoverBound (2 * (m : ℝ)) ∧
        hitWeight F.graph (1 / (b : ℝ) ^ 40) ≤
          Real.exp (-(m : ℝ) / ((b : ℝ) ^ 30 * ((h : ℝ) + 2) ^ 12)))
    (hS07 : ∀ᶠ b : ℕ in atTop, ∃ κ : ℝ, 0 < κ ∧
      ∀ᶠ a : ℕ in atTop, ∃ (H : SimpleGraph (Fin a)) (P : Finset (Fin a)),
        Indep H P ∧ (1 - 2 / (b : ℝ)) * (a : ℝ) ≤ (P.card : ℝ) ∧
        (∀ v ∈ P, ∀ x y, x ≠ y → H.Adj v x → H.Adj v y → H.Adj x y) ∧
        (∀ I : Finset (Fin a), Indep H I →
          ((P.filter fun v => ∃ u ∈ I, H.Adj u v).card : ℝ) ≤
            2 * (a : ℝ) / (b : ℝ)) ∧
        TauStrict H (κ * (a : ℝ) / (Real.log (a : ℝ)) ^ 12)) :
    ∀ᶠ b : ℕ in atTop,
      ∃ k0 p0 η : ℝ, 0 < k0 ∧ 0 < p0 ∧ p0 < 1 ∧ 0 < η ∧
        ∀ᶠ X : ℝ in atTop, ∃ (n A : ℕ) (F : LeafGuard b n),
          F.Valid ∧ F.leaves.card = A ∧
          (1 - 1 / (b : ℝ) ^ 10) * (b : ℝ) * X ≤ (A : ℝ) ∧
          (A : ℝ) ≤ (b : ℝ) * X ∧
          (∀ j, (F.leafColor j).card * b = A ∧
            k0 * X ≤ ((F.leafColor j).card : ℝ) ∧
            k0 * X ≤ ((F.guardColor j).card : ℝ) ∧
            ((F.guardColor j).card : ℝ) ≤ 66 * X / (b : ℝ) ^ 4) ∧
          F.CoverBound (16 * (A : ℝ) / (b : ℝ)) ∧
          hitWeight F.graph p0 ≤ Real.exp (-η * X / (Real.log (Real.log X)) ^ 36) := by
  filter_upwards [hS06, hS07, GridParams.exists_of_G01, eventually_ge_atTop (100 : ℕ)]
    with b hbS06 hbS07 hbGrid hb
  obtain ⟨κ, hκ, hS07a⟩ := hbS07
  obtain ⟨A₀, hA₀⟩ := Filter.eventually_atTop.mp hS07a
  obtain ⟨Z₀, hZ₀⟩ := Filter.eventually_atTop.mp hbGrid
  have hbR : (100 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by linarith
  let k0 : ℝ := 1 / (b : ℝ) ^ 6
  let p : ℝ := 1 / (b : ℝ) ^ 40
  let p0 : ℝ := p / 16
  let C_D : ℝ := κ / (2 * (3 * (b : ℝ) ^ 9) ^ 12)
  let η : ℝ := C_D / (256 * (b : ℝ) ^ 46)
  have hp0_pos : 0 < p0 := by positivity
  have hp0_lt1 : p0 < 1 := by
    have : (1 : ℝ) ≤ (b : ℝ) ^ 40 := one_le_pow₀ hb1
    have hp1 : p ≤ 1 := by rw [div_le_one (by positivity)]; exact this
    show p / 16 < 1; linarith only [hp1]
  have hη_pos : 0 < η := by positivity
  refine ⟨k0, p0, η, by positivity, hp0_pos, hp0_lt1, hη_pos, ?_⟩
  rw [Filter.eventually_atTop]
  -- Pick a single explicit threshold `V₀` for `v = log (log X)`.
  let V₀ : ℝ := max (max (max Z₀ ((A₀ : ℝ) + 10)) (max 400 (384 * (b : ℝ) ^ 9)))
    (max (max (Real.exp κ + 3) (4 * max (Real.log (2 * (b : ℝ) ^ 100)) 0 +
      4 * max (Real.log (4 * (b : ℝ) ^ 46 * Real.log (4 * (b : ℝ)))) 0))
    (max (4 * max (Real.log (4 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12)) 0 + 100)
      (4 * max (Real.log (4 / η)) 0 + 12 + max (Real.log (32 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12)) 0)))
  refine ⟨Real.exp (Real.exp V₀), fun X hX => ?_⟩
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hlogX_ge : Real.exp V₀ ≤ Real.log X := by
    rw [← Real.log_exp (Real.exp V₀)]
    exact Real.log_le_log (Real.exp_pos _) hX
  have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le (Real.exp_pos _) hlogX_ge
  let v : ℝ := Real.log (Real.log X)
  have hv_ge_V0 : V₀ ≤ v := by
    rw [← Real.log_exp V₀]
    exact Real.log_le_log (Real.exp_pos _) hlogX_ge
  have hexpv_eq : Real.exp v = Real.log X := Real.exp_log hlogX_pos
  have hv_Z0 : Z₀ ≤ v := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hv_ge_V0)
  have hv_A0 : (A₀ : ℝ) + 10 ≤ v := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hv_ge_V0)
  have hv_400 : 400 ≤ v := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hv_ge_V0)
  have hv_b9 : 384 * (b : ℝ) ^ 9 ≤ v := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hv_ge_V0)
  have hv_κ : Real.exp κ + 3 ≤ v := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) hv_ge_V0)
  have hv_c1 : 4 * max (Real.log (2 * (b : ℝ) ^ 100)) 0 +
      4 * max (Real.log (4 * (b : ℝ) ^ 46 * Real.log (4 * (b : ℝ)))) 0 ≤ v :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_trans (le_max_right _ _) hv_ge_V0)
  have hv_c2 : 4 * max (Real.log (4 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12)) 0 + 100 ≤ v :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) hv_ge_V0)
  have hv_c3 : 4 * max (Real.log (4 / η)) 0 + 12 +
      max (Real.log (32 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12)) 0 ≤ v :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) hv_ge_V0)
  have hv_pos : 0 < v := by linarith
  have hv_le_expv : v ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
  -- Obtain grid at parameter `v`
  obtain ⟨g, hgb, hgL, hgf, hgd, hgt, hgt_pos⟩ := hZ₀ v hv_Z0
  have hM_pos : 0 < g.M := g.M_pos
  have hMR : (0 : ℝ) < (g.M : ℝ) := Nat.cast_pos.mpr hM_pos
  have htR : (0 : ℝ) < (g.t : ℝ) := Nat.cast_pos.mpr hgt_pos
  -- Upper bound on `log M` and `log t`
  have hf_le : (g.f : ℝ) ≤ (b : ℝ) ^ 5 * v ^ 2 := by
    rw [hgf]
    have hlt := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (b : ℝ) ^ 4 * v ^ 2)).le
    have h1 : (1 : ℝ) ≤ (b : ℝ) ^ 4 * v ^ 2 := by
      have : (1 : ℝ) ≤ (b : ℝ) ^ 4 := one_le_pow₀ hb1
      nlinarith only [this, hv_400]
    have h2 : 2 * ((b : ℝ) ^ 4 * v ^ 2) ≤ (b : ℝ) ^ 5 * v ^ 2 := by
      rw [show (b : ℝ) ^ 5 * v ^ 2 = (b : ℝ) * ((b : ℝ) ^ 4 * v ^ 2) by ring]
      nlinarith only [hbR, h1]
    linarith
  have hf_ge : (b : ℝ) ^ 4 * v ^ 2 ≤ (g.f : ℝ) := by rw [hgf]; exact Nat.le_ceil _
  have hQ_le : (g.Q : ℝ) ≤ v ^ 3 := by
    change ((g.L * g.f : ℕ) : ℝ) ≤ v ^ 3
    push_cast; rw [hgL]; push_cast
    have hb7 : (b : ℝ) ^ 7 ≤ v := by
      have : (b : ℝ) ^ 7 ≤ (b : ℝ) ^ 9 := pow_le_pow_right₀ hb1 (by norm_num)
      linarith
    calc (b : ℝ) ^ 2 * (g.f : ℝ) ≤ (b : ℝ) ^ 2 * ((b : ℝ) ^ 5 * v ^ 2) :=
          mul_le_mul_of_nonneg_left hf_le (by positivity)
      _ = (b : ℝ) ^ 7 * v ^ 2 := by ring
      _ ≤ v * v ^ 2 := mul_le_mul_of_nonneg_right hb7 (by positivity)
      _ = v ^ 3 := by ring
  have hQ_pos : (0 : ℝ) < (g.Q : ℝ) := Nat.cast_pos.mpr g.Q_pos
  have hd_le : (g.d : ℝ) ≤ (b : ℝ) ^ 9 * v ^ 2 := by
    rw [hgd, hgL]; push_cast
    calc ((b : ℝ) ^ 2) ^ 2 * (g.f : ℝ) ≤ (b : ℝ) ^ 4 * ((b : ℝ) ^ 5 * v ^ 2) := by
          rw [show ((b : ℝ) ^ 2) ^ 2 = (b : ℝ) ^ 4 by ring]
          exact mul_le_mul_of_nonneg_left hf_le (by positivity)
      _ = (b : ℝ) ^ 9 * v ^ 2 := by ring
  have hlogM_le : Real.log (g.M : ℝ) ≤ 3 * (b : ℝ) ^ 9 * v ^ 3 := by
    change Real.log ((g.Q ^ g.d : ℕ) : ℝ) ≤ _
    rw [Nat.cast_pow, Real.log_pow]
    have hlogQ : Real.log (g.Q : ℝ) ≤ 3 * v := by
      calc Real.log (g.Q : ℝ) ≤ Real.log (v ^ 3) := Real.log_le_log hQ_pos hQ_le
        _ = (3 : ℕ) * Real.log v := Real.log_pow v 3
        _ ≤ 3 * v := by norm_num; linarith [Real.log_le_sub_one_of_pos hv_pos]
    have hlogQ_nn : 0 ≤ Real.log (g.Q : ℝ) := Real.log_nonneg (by exact_mod_cast g.Q_pos)
    calc (g.d : ℝ) * Real.log (g.Q : ℝ)
        ≤ ((b : ℝ) ^ 9 * v ^ 2) * (3 * v) := mul_le_mul hd_le hlogQ hlogQ_nn (by positivity)
      _ = 3 * (b : ℝ) ^ 9 * v ^ 3 := by ring
  have ht_ge : Real.exp (v ^ 2) ≤ (g.t : ℝ) := by rw [hgt]; exact Nat.le_ceil _
  have ht_le : (g.t : ℝ) ≤ Real.exp (2 * v ^ 2) := by
    rw [hgt]
    have h1 := (Nat.ceil_lt_add_one (Real.exp_pos (v ^ 2)).le).le
    have h2 : (1 : ℝ) ≤ Real.exp (v ^ 2) := Real.one_le_exp (by positivity)
    have h3 : (2 : ℝ) ≤ Real.exp (v ^ 2) := two_le_exp_one.trans (Real.exp_le_exp.mpr (by nlinarith only [hv_400]))
    calc (⌈Real.exp (v ^ 2)⌉₊ : ℝ) ≤ 2 * Real.exp (v ^ 2) := by linarith
      _ ≤ Real.exp (v ^ 2) * Real.exp (v ^ 2) := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = Real.exp (2 * v ^ 2) := by rw [← Real.exp_add]; ring_nf
  have hlogt_le : Real.log (g.t : ℝ) ≤ (b : ℝ) ^ 9 * v ^ 3 := by
    have h1 : Real.log (g.t : ℝ) ≤ 2 * v ^ 2 := by
      rw [← Real.log_exp (2 * v ^ 2)]
      exact Real.log_le_log htR ht_le
    have h2 : (2 : ℝ) ≤ (b : ℝ) ^ 9 := by
      calc (2 : ℝ) ≤ (b : ℝ) ^ 1 := by linarith
        _ ≤ (b : ℝ) ^ 9 := pow_le_pow_right₀ hb1 (by norm_num)
    have h3 : 2 * v ^ 2 ≤ (b : ℝ) ^ 9 * v ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
    have h4 : (b : ℝ) ^ 9 * v ^ 2 ≤ (b : ℝ) ^ 9 * v ^ 3 := by
      rw [show (b : ℝ) ^ 9 * v ^ 3 = (b : ℝ) ^ 9 * v ^ 2 * v by ring]
      nlinarith only [hv_400, show (0 : ℝ) ≤ (b : ℝ) ^ 9 * v ^ 2 by positivity]
    linarith
  have hlogMt_le : Real.log ((g.M : ℝ) * (g.t : ℝ)) ≤ Real.log X / 4 := by
    rw [Real.log_mul hMR.ne' htR.ne', ← hexpv_eq]
    have h1 : 4 * (b : ℝ) ^ 9 * v ^ 3 ≤ v ^ 4 / 96 := by
      rw [le_div_iff₀ (by norm_num), show v ^ 4 = v * v ^ 3 by ring]
      nlinarith only [hv_b9, show (0 : ℝ) ≤ v ^ 3 by positivity]
    have h2 := pow_four_div_24_le_exp hv_pos.le
    linarith
  -- Lower bound on `g.M` and `g.numBlocks`
  have hd_pos : 1 ≤ g.d := by
    rw [hgd, hgL]
    have : 1 ≤ g.f := g.hf
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hM_ge_Q : (g.Q : ℝ) ≤ (g.M : ℝ) := by
    change ((g.Q : ℕ) : ℝ) ≤ ((g.Q ^ g.d : ℕ) : ℝ)
    exact_mod_cast Nat.le_self_pow (by omega : g.d ≠ 0) g.Q
  have hM_ge_v : 2 * v ≤ (g.M : ℝ) := by
    have hQ_ge : 2 * v ≤ (g.Q : ℝ) := by
      change 2 * v ≤ ((g.L * g.f : ℕ) : ℝ)
      push_cast; rw [hgL]; push_cast
      have hb4 : (1 : ℝ) ≤ (b : ℝ) ^ 4 := one_le_pow₀ hb1
      have hfv : v ^ 2 ≤ (g.f : ℝ) := by nlinarith only [hf_ge, hb4, hv_400]
      have hb2 : (100 : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith only [hbR]
      nlinarith only [hfv, hb2, hv_400]
    linarith
  have ha_ge_halfM : (g.M : ℝ) / 2 ≤ (g.numBlocks : ℝ) := by
    let p0i : Fin g.t := ⟨0, hgt_pos⟩
    have hge := g.card_blocks_ge p0i
    rw [g.card_blocks p0i, hgb] at hge
    have hinv : 4 / (b : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hb_pos (by norm_num)]; linarith only [hbR]
    nlinarith only [hge, hinv, hMR]
  have ha_le_M : (g.numBlocks : ℝ) ≤ (g.M : ℝ) := by
    let p0i : Fin g.t := ⟨0, hgt_pos⟩
    rw [← g.card_blocks p0i, ← g.card_Pt]
    exact_mod_cast Finset.card_le_univ (g.blocks p0i)
  have ha_ge_v : v ≤ (g.numBlocks : ℝ) := by linarith
  have ha_ge_A0 : A₀ ≤ g.numBlocks := by
    exact_mod_cast (by linarith : (A₀ : ℝ) ≤ (g.numBlocks : ℝ))
  have ha_ge_3 : (3 : ℝ) ≤ (g.numBlocks : ℝ) := by linarith
  have hloga_pos : 0 < Real.log (g.numBlocks : ℝ) := Real.log_pos (by linarith)
  have hloga_le : Real.log (g.numBlocks : ℝ) ≤ 3 * (b : ℝ) ^ 9 * v ^ 3 :=
    (Real.log_le_log (by linarith) ha_le_M).trans hlogM_le
  -- `X / M ≥ 2 * exp (log X / 2)` etc.
  have hlogX_half : Real.log X / 2 ≤ Real.log (X / (g.M : ℝ)) := by
    rw [Real.log_div hX_pos.ne' hMR.ne']
    have hlogM_le4 : Real.log (g.M : ℝ) ≤ Real.log X / 4 := by
      have hlogt_nn : 0 ≤ Real.log (g.t : ℝ) := Real.log_nonneg (by exact_mod_cast hgt_pos)
      rw [Real.log_mul hMR.ne' htR.ne'] at hlogMt_le
      linarith
    linarith
  have hXM_mt : 2 * (b : ℝ) ^ 100 * (g.t : ℝ) ≤ X / (g.M : ℝ) := by
    rw [le_div_iff₀ hMR]
    have h1 : Real.log (2 * (b : ℝ) ^ 100) ≤ Real.log X / 4 := by
      rw [← hexpv_eq]
      have : 4 * max (Real.log (2 * (b : ℝ) ^ 100)) 0 ≤ v := by
        have : 0 ≤ max (Real.log (4 * (b : ℝ) ^ 46 * Real.log (4 * (b : ℝ)))) 0 := le_max_right _ _
        linarith
      linarith [le_max_left (Real.log (2 * (b : ℝ) ^ 100)) 0]
    have hlog : Real.log (2 * (b : ℝ) ^ 100 * (g.t : ℝ) * (g.M : ℝ)) ≤ Real.log X := by
      rw [show 2 * (b : ℝ) ^ 100 * (g.t : ℝ) * (g.M : ℝ) =
          (2 * (b : ℝ) ^ 100) * ((g.M : ℝ) * (g.t : ℝ)) by ring,
        Real.log_mul (by positivity) (by positivity)]
      linarith [hlogX_pos]
    exact (Real.log_le_log_iff (by positivity) hX_pos).mp hlog
  have hXM_b100 : (b : ℝ) ^ 100 ≤ X / (g.M : ℝ) := by
    have ht1 : (1 : ℝ) ≤ (g.t : ℝ) := by exact_mod_cast hgt_pos
    nlinarith only [hXM_mt, ht1, show (0 : ℝ) < (b : ℝ) ^ 100 by positivity]
  -- Obtain S06 seed at scale `X / M` and S07 index graph at order `g.numBlocks`
  obtain ⟨m, h, gsz, nF, F_lg, hm_lo, hm_hi, _, hh_hi, hg_lo, hg_hi, _,
      hF_cols, hF_val, hF_cov, hF_hit⟩ := hbS06 (X / (g.M : ℝ)) hXM_b100
  obtain ⟨Hidx, P, _, hPcard, hPclique, hPcov, hTau⟩ := hA₀ g.numBlocks ha_ge_A0
  have hb10 : (2 : ℝ) ≤ (b : ℝ) ^ 10 := by
    calc (2 : ℝ) ≤ (b : ℝ) ^ 1 := by linarith
      _ ≤ (b : ℝ) ^ 10 := pow_le_pow_right₀ hb1 (by norm_num)
  have hm_half : X / (g.M : ℝ) / 2 ≤ (m : ℝ) := by
    have hinv : 1 / (b : ℝ) ^ 10 ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hb10
    nlinarith only [hm_lo, hinv, show 0 < X / (g.M : ℝ) by positivity]
  have hm_t : 2 * (b : ℝ) ^ 6 * (g.t : ℝ) ≤ (m : ℝ) := by
    have hb94 : (2 : ℝ) ≤ (b : ℝ) ^ 94 := by
      calc (2 : ℝ) ≤ (b : ℝ) ^ 1 := by linarith
        _ ≤ (b : ℝ) ^ 94 := pow_le_pow_right₀ hb1 (by norm_num)
    have : 2 * (b : ℝ) ^ 6 * (g.t : ℝ) ≤ (b : ℝ) ^ 100 * (g.t : ℝ) := by
      rw [show (b : ℝ) ^ 100 * (g.t : ℝ) = (b : ℝ) ^ 94 * ((b : ℝ) ^ 6 * (g.t : ℝ)) by ring]
      nlinarith only [hb94, show (0 : ℝ) < (b : ℝ) ^ 6 * (g.t : ℝ) by positivity]
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith [show (0 : ℝ) < 2 * (b : ℝ) ^ 6 * (g.t : ℝ) by positivity]
  have hm_exp : Real.exp (Real.log X / 2) / 2 ≤ (m : ℝ) := by
    have h1 : Real.exp (Real.log X / 2) ≤ X / (g.M : ℝ) := by
      rw [← Real.exp_log (show 0 < X / (g.M : ℝ) by positivity)]
      exact Real.exp_le_exp.mpr hlogX_half
    linarith
  have hlog2m : Real.log X / 2 ≤ Real.log (2 * (m : ℝ)) := by
    rw [← Real.log_exp (Real.log X / 2)]
    exact Real.log_le_log (Real.exp_pos _) (by linarith)
  have hm_big1 : 2 * (b : ℝ) ^ 46 * Real.log (4 * (b : ℝ)) ≤ (m : ℝ) := by
    have hpos : 0 < 4 * (b : ℝ) ^ 46 * Real.log (4 * (b : ℝ)) := by
      have : 0 < Real.log (4 * (b : ℝ)) := Real.log_pos (by linarith)
      positivity
    have h1 : Real.log (4 * (b : ℝ) ^ 46 * Real.log (4 * (b : ℝ))) ≤ Real.log X / 2 := by
      rw [← hexpv_eq]
      have : 0 ≤ max (Real.log (2 * (b : ℝ) ^ 100)) 0 := le_max_right _ _
      linarith [le_max_left (Real.log (4 * (b : ℝ) ^ 46 * Real.log (4 * (b : ℝ)))) 0]
    have h2 : 4 * (b : ℝ) ^ 46 * Real.log (4 * (b : ℝ)) ≤ 2 * (m : ℝ) :=
      (Real.log_le_log_iff hpos (by positivity)).mp (h1.trans hlog2m)
    linarith
  have hh2_le : ((h : ℝ) + 2) ≤ 2 * Real.exp v := by
    have hM1 : (1 : ℝ) ≤ (g.M : ℝ) := by exact_mod_cast hM_pos
    have hm_le_X : (m : ℝ) ≤ X := hm_hi.trans (div_le_self hX_pos.le hM1)
    have hlogm : Real.log (m : ℝ) ≤ Real.exp v := by
      rw [hexpv_eq]; exact Real.log_le_log hm_pos hm_le_X
    linarith
  have hh2_pow : ((h : ℝ) + 2) ^ 12 ≤ (2 : ℝ) ^ 12 * Real.exp (12 * v) := by
    calc ((h : ℝ) + 2) ^ 12 ≤ (2 * Real.exp v) ^ 12 := pow_le_pow_left₀ (by positivity) hh2_le 12
      _ = (2 : ℝ) ^ 12 * (Real.exp v) ^ 12 := mul_pow _ _ _
      _ = (2 : ℝ) ^ 12 * Real.exp (12 * v) := by rw [← Real.exp_nat_mul]; norm_num
  have h12v_le : 12 * v ≤ Real.exp v / 4 := by
    have h := sq_div_two_le_exp hv_pos.le
    nlinarith only [h, hv_400]
  have hm_big2 : 2 * (b : ℝ) ^ 30 * ((h : ℝ) + 2) ^ 12 ≤ (m : ℝ) := by
    have hpos : 0 < 4 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12 := by positivity
    have h1 : Real.log (4 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12) ≤ Real.exp v / 4 := by
      have hml : 4 * Real.log (4 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12) + 100 ≤ Real.exp v :=
        ((add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ 0) (by norm_num)) le_rfl).trans hv_c2).trans hv_le_expv
      have h4 : 4 * Real.log (4 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12) ≤ Real.exp v :=
        (le_add_of_nonneg_right (by norm_num)).trans hml
      rw [le_div_iff₀ (by norm_num), mul_comm]; exact h4
    have h2 : Real.log (4 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12) + 12 * v ≤ Real.log X / 2 := by
      rw [← hexpv_eq]; linarith
    have h3 : 4 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12 * Real.exp (12 * v) ≤ Real.exp (Real.log X / 2) := by
      calc 4 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12 * Real.exp (12 * v)
          = Real.exp (Real.log (4 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12)) * Real.exp (12 * v) := by
            rw [Real.exp_log hpos]
        _ = Real.exp (Real.log (4 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12) + 12 * v) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (Real.log X / 2) := Real.exp_le_exp.mpr h2
    have h4 : 4 * (b : ℝ) ^ 30 * ((h : ℝ) + 2) ^ 12 ≤
        4 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12 * Real.exp (12 * v) := by
      rw [show 4 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12 * Real.exp (12 * v) =
        4 * (b : ℝ) ^ 30 * ((2 : ℝ) ^ 12 * Real.exp (12 * v)) by ring]
      exact mul_le_mul_of_nonneg_left hh2_pow (by positivity)
    linarith
  have ht_h : 32 * (b : ℝ) ^ 30 * ((h : ℝ) + 2) ^ 12 ≤ (g.t : ℝ) := by
    have hpos : 0 < 32 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12 := by positivity
    have h1 : 12 * v + Real.log (32 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12) ≤ v ^ 2 := by
      have hc : 12 + Real.log (32 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12) ≤ v := by
        have ha0 : (0 : ℝ) ≤ 4 * max (Real.log (4 / η)) 0 :=
          mul_nonneg (by norm_num) (le_max_right _ 0)
        have hb0 := le_max_left (Real.log (32 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12)) 0
        have hstep : 0 + 12 + Real.log (32 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12) ≤
            4 * max (Real.log (4 / η)) 0 + 12 + max (Real.log (32 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12)) 0 :=
          add_le_add (add_le_add ha0 le_rfl) hb0
        rw [zero_add] at hstep
        exact hstep.trans hv_c3
      nlinarith only [hc, hv_400]
    have h2 : 32 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12 * Real.exp (12 * v) ≤ Real.exp (v ^ 2) := by
      calc _ = Real.exp (Real.log (32 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12)) * Real.exp (12 * v) := by
              rw [Real.exp_log hpos]
        _ = Real.exp (Real.log (32 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12) + 12 * v) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (v ^ 2) := Real.exp_le_exp.mpr (by linarith)
    calc 32 * (b : ℝ) ^ 30 * ((h : ℝ) + 2) ^ 12
        ≤ 32 * (b : ℝ) ^ 30 * ((2 : ℝ) ^ 12 * Real.exp (12 * v)) :=
          mul_le_mul_of_nonneg_left hh2_pow (by positivity)
      _ = 32 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12 * Real.exp (12 * v) := by ring
      _ ≤ (g.t : ℝ) := h2.trans ht_ge
  have hκ_loga : κ ≤ (Real.log (g.numBlocks : ℝ)) ^ 12 := by
    have h1 : κ ≤ Real.log (g.numBlocks : ℝ) := by
      rw [← Real.log_exp κ]
      exact Real.log_le_log (Real.exp_pos κ) (by linarith)
    have h2 : (1 : ℝ) ≤ Real.log (g.numBlocks : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by
        have := Real.exp_one_lt_d9; linarith)
    calc κ ≤ (Real.log (g.numBlocks : ℝ)) ^ 1 := by simpa using h1
      _ ≤ (Real.log (g.numBlocks : ℝ)) ^ 12 := pow_le_pow_right₀ h2 (by norm_num)
  have hmD : 128 * (b : ℝ) ^ 46 * η * X / v ^ 36 ≤
      (m : ℝ) * (κ * (g.numBlocks : ℝ) / (Real.log (g.numBlocks : ℝ)) ^ 12) := by
    have hloga12 : (Real.log (g.numBlocks : ℝ)) ^ 12 ≤ (3 * (b : ℝ) ^ 9) ^ 12 * v ^ 36 := by
      calc (Real.log (g.numBlocks : ℝ)) ^ 12
          ≤ (3 * (b : ℝ) ^ 9 * v ^ 3) ^ 12 := pow_le_pow_left₀ hloga_pos.le hloga_le 12
        _ = (3 * (b : ℝ) ^ 9) ^ 12 * v ^ 36 := by ring
    have hDa_ge : C_D * (g.M : ℝ) / v ^ 36 ≤
        κ * (g.numBlocks : ℝ) / (Real.log (g.numBlocks : ℝ)) ^ 12 := by
      calc C_D * (g.M : ℝ) / v ^ 36
          = κ * ((g.M : ℝ) / 2) / ((3 * (b : ℝ) ^ 9) ^ 12 * v ^ 36) := by simp only [C_D]; ring
        _ ≤ κ * (g.numBlocks : ℝ) / ((3 * (b : ℝ) ^ 9) ^ 12 * v ^ 36) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha_ge_halfM hκ.le) (by positivity)
        _ ≤ κ * (g.numBlocks : ℝ) / (Real.log (g.numBlocks : ℝ)) ^ 12 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hloga12
    calc 128 * (b : ℝ) ^ 46 * η * X / v ^ 36
        = (X / (g.M : ℝ) / 2) * (C_D * (g.M : ℝ) / v ^ 36) := by
          simp only [η]; field_simp; ring
      _ ≤ (m : ℝ) * (κ * (g.numBlocks : ℝ) / (Real.log (g.numBlocks : ℝ)) ^ 12) :=
          mul_le_mul hm_half hDa_ge (by positivity) hm_pos.le
  have hpref : 2 + 2 * (g.t : ℝ) * (g.M : ℝ) ≤ η * X / v ^ 36 := by
    have h1 : (1 : ℝ) ≤ (g.t : ℝ) * (g.M : ℝ) := by
      have : (1 : ℝ) ≤ (g.t : ℝ) := by exact_mod_cast hgt_pos
      have : (1 : ℝ) ≤ (g.M : ℝ) := by exact_mod_cast hM_pos
      exact one_le_mul_of_one_le_of_one_le ‹_› this
    have h4mt : 4 * (g.t : ℝ) * (g.M : ℝ) * v ^ 36 / η ≤ X := by
      have hlog4η : Real.log (4 / η) ≤ Real.log X / 4 := by
        rw [← hexpv_eq]
        have ha0 : 4 * Real.log (4 / η) ≤ 4 * max (Real.log (4 / η)) 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ 0) (by norm_num)
        have hb0 : (0 : ℝ) ≤ max (Real.log (32 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12)) 0 := le_max_right _ 0
        have hstep : 4 * Real.log (4 / η) + 0 + 0 ≤
            4 * max (Real.log (4 / η)) 0 + 12 + max (Real.log (32 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12)) 0 :=
          add_le_add (add_le_add ha0 (by norm_num)) hb0
        rw [add_zero, add_zero] at hstep
        have h4 : 4 * Real.log (4 / η) ≤ Real.exp v := (hstep.trans hv_c3).trans hv_le_expv
        linarith only [h4]
      have h36v : Real.log (v ^ 36) ≤ Real.log X / 4 := by
        rw [Real.log_pow, ← hexpv_eq]
        have hlv : Real.log v ≤ v := by linarith only [Real.log_le_sub_one_of_pos hv_pos]
        have hsq := sq_div_two_le_exp hv_pos.le
        push_cast
        nlinarith only [hlv, hsq, hv_400]
      have hlog : Real.log ((4 / η) * ((g.M : ℝ) * (g.t : ℝ)) * v ^ 36) ≤ Real.log X := by
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity)]
        linarith only [hlog4η, hlogMt_le, h36v, hlogX_pos]
      have hex := (Real.log_le_log_iff (by positivity) hX_pos).mp hlog
      rwa [show (4 / η) * ((g.M : ℝ) * (g.t : ℝ)) * v ^ 36 =
        4 * (g.t : ℝ) * (g.M : ℝ) * v ^ 36 / η by ring] at hex
    have h4le : 4 * (g.t : ℝ) * (g.M : ℝ) ≤ η * X / v ^ 36 := by
      rw [le_div_iff₀ (by positivity)]
      have h := (div_le_iff₀ hη_pos).mp h4mt
      linarith only [h, mul_comm X η]
    linarith only [h1, h4le]
  exact I04_inner_step hb g hgb hgL hgt_pos hX_pos rfl (by linarith) hκ hη_pos F_lg
    hm_lo hm_hi hh_hi hg_lo hg_hi (fun j => (hF_cols j).1) (fun j => (hF_cols j).2)
    hF_val hF_cov hF_hit Hidx P hPcard hPclique hPcov hTau
    hm_big1 hm_big2 hm_t ht_h hloga_pos hκ_loga hmD hpref

/-- **I04 (Unconditional inner pin lemma):** Instantiates `I04_inner_pin_of_seed` with
    `S06_phase_seed` and `S07_index_graph`. -/
theorem I04_inner_pin :
    ∀ᶠ b : ℕ in atTop,
      ∃ k0 p0 η : ℝ, 0 < k0 ∧ 0 < p0 ∧ p0 < 1 ∧ 0 < η ∧
        ∀ᶠ X : ℝ in atTop, ∃ (n A : ℕ) (F : LeafGuard b n),
          F.Valid ∧ F.leaves.card = A ∧
          (1 - 1 / (b : ℝ) ^ 10) * (b : ℝ) * X ≤ (A : ℝ) ∧
          (A : ℝ) ≤ (b : ℝ) * X ∧
          (∀ j, (F.leafColor j).card * b = A ∧
            k0 * X ≤ ((F.leafColor j).card : ℝ) ∧
            k0 * X ≤ ((F.guardColor j).card : ℝ) ∧
            ((F.guardColor j).card : ℝ) ≤ 66 * X / (b : ℝ) ^ 4) ∧
          F.CoverBound (16 * (A : ℝ) / (b : ℝ)) ∧
          hitWeight F.graph p0 ≤ Real.exp (-η * X / (Real.log (Real.log X)) ^ 36) :=
  I04_inner_pin_of_seed S06_phase_seed S07_index_graph

end

end JSP496
