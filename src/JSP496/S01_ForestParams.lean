module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/- S01: Forest parameters, slot budgets, and exact numeric tail bounds for `PHASE-SEED.md`.
   Zero project dependencies; explicit threshold `1000 ≤ b`. -/

namespace JSP496

open scoped BigOperators
open Filter

/-- Guard multiplicity `w_j` per listed slot at level `j` (`w_0 = 1`, `w_j = ⌈D^{j-1}/j^2⌉` for `j ≥ 1`). -/
def forestW (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => ((b ^ 6) ^ k + (k + 1) ^ 2 - 1) / (k + 1) ^ 2

private lemma nat_ceil_div_mul_ge (a q : ℕ) (hq : 0 < q) : a ≤ ((a + q - 1) / q) * q := by
  have h := Nat.div_add_mod (a + q - 1) q
  have hm := Nat.mod_lt (a + q - 1) hq
  rw [mul_comm] at h
  omega

private lemma nat_ceil_div_mul_lt (a q : ℕ) (hq : 0 < q) : ((a + q - 1) / q) * q < a + q := by
  have h := Nat.div_add_mod (a + q - 1) q
  rw [mul_comm] at h
  omega

theorem forestW_succ_mul_sq_ge (b k : ℕ) :
    (b ^ 6) ^ k ≤ forestW b (k + 1) * (k + 1) ^ 2 := by
  simpa [forestW] using nat_ceil_div_mul_ge ((b ^ 6) ^ k) ((k + 1) ^ 2) (by positivity)

theorem forestW_succ_mul_sq_lt (b k : ℕ) :
    forestW b (k + 1) * (k + 1) ^ 2 < (b ^ 6) ^ k + (k + 1) ^ 2 := by
  simpa [forestW] using nat_ceil_div_mul_lt ((b ^ 6) ^ k) ((k + 1) ^ 2) (by positivity)

theorem forestW_pos (b j : ℕ) (hb : 1 ≤ b) : 1 ≤ forestW b j := by
  cases j with
  | zero => simp [forestW]
  | succ k =>
    have h1 : 1 ≤ (b ^ 6) ^ k := one_le_pow₀ (one_le_pow₀ hb)
    have h2 : (b ^ 6) ^ k ≤ forestW b (k + 1) * (k + 1) ^ 2 := forestW_succ_mul_sq_ge b k
    by_contra h0
    have : forestW b (k + 1) = 0 := by omega
    simp [this] at h2
    omega

private lemma pow_64_ge_cube (k : ℕ) : (k + 1) ^ 3 ≤ 64 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : (k + 2) ≤ 2 * (k + 1) := by omega
    calc (k + 1 + 1) ^ 3 ≤ (2 * (k + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * (k + 1) ^ 3 := by ring
      _ ≤ 64 * (k + 1) ^ 3 := by omega
      _ ≤ 64 * 64 ^ k := Nat.mul_le_mul_left 64 ih
      _ = 64 ^ (k + 1) := by ring

theorem forestW_ge_level (b j : ℕ) (hb : 2 ≤ b) : j ≤ forestW b j := by
  cases j with
  | zero => simp [forestW]
  | succ k =>
    have h64 : 64 ≤ b ^ 6 := by
      calc 64 = 2 ^ 6 := by norm_num
        _ ≤ b ^ 6 := Nat.pow_le_pow_left hb 6
    have hcube : (k + 1) * (k + 1) ^ 2 ≤ (b ^ 6) ^ k := by
      calc (k + 1) * (k + 1) ^ 2 = (k + 1) ^ 3 := by ring
        _ ≤ 64 ^ k := pow_64_ge_cube k
        _ ≤ (b ^ 6) ^ k := Nat.pow_le_pow_left h64 k
    have hge := forestW_succ_mul_sq_ge b k
    exact Nat.le_of_mul_le_mul_right (hcube.trans hge) (by positivity)

theorem forestW_ge_max (b j : ℕ) (hb : 2 ≤ b) : max 1 j ≤ forestW b j :=
  max_le (forestW_pos b j (by omega)) (forestW_ge_level b j hb)

theorem forestW_succ_real_le (b k : ℕ) :
    (forestW b (k + 1) : ℝ) ≤
      (((b ^ 6 : ℕ) : ℝ) ^ k) / (((k + 1 : ℕ) : ℝ) ^ 2) + 1 := by
  have hlt : (forestW b (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) ^ 2) <
      (((b ^ 6 : ℕ) : ℝ) ^ k) + (((k + 1 : ℕ) : ℝ) ^ 2) := by
    exact_mod_cast forestW_succ_mul_sq_lt b k
  have hpos : (0 : ℝ) < (((k + 1 : ℕ) : ℝ) ^ 2) := by positivity
  have hlt2 : (forestW b (k + 1) : ℝ) <
      (((b ^ 6 : ℕ) : ℝ) ^ k) / (((k + 1 : ℕ) : ℝ) ^ 2) + 1 := by
    rw [div_add_one hpos.ne', lt_div_iff₀ hpos]
    exact hlt
  exact hlt2.le

private lemma sum_inv_succ_mul_succ (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / ((j : ℝ) * ((j : ℝ) + 1)) = 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    push_cast
    field_simp
    ring

theorem sum_inv_sq_succ_le_one (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (((j + 1 : ℕ) : ℝ) ^ 2) ≤ 1 := by
  have h1 : ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (((j + 1 : ℕ) : ℝ) ^ 2) ≤
      ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / ((j : ℝ) * ((j : ℝ) + 1)) := by
    apply Finset.sum_le_sum
    intro j hj
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have hpos : (0 : ℝ) < (j : ℝ) * ((j : ℝ) + 1) := by positivity
    apply one_div_le_one_div_of_le hpos
    push_cast; nlinarith
  refine h1.trans ?_
  rw [sum_inv_succ_mul_succ]
  have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  linarith

theorem sum_inv_sq_le_two (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / ((j : ℝ) ^ 2) ≤ 2 := by
  cases n with
  | zero => norm_num
  | succ n =>
    have hsplit : ∑ j ∈ Finset.Icc 1 (n + 1), (1 : ℝ) / ((j : ℝ) ^ 2) =
        1 + ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (((j + 1 : ℕ) : ℝ) ^ 2) := by
      have hIcc : Finset.Icc 1 (n + 1) = insert 1 ((Finset.Icc 1 n).image (· + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
        constructor
        · intro hx
          by_cases hx1 : x = 1
          · exact Or.inl hx1
          · exact Or.inr ⟨x - 1, by omega, by omega⟩
        · rintro (rfl | ⟨y, hy, rfl⟩) <;> omega
      rw [hIcc, Finset.sum_insert (by simp), Finset.sum_image (by intro a _ b _ h; dsimp at h; omega)]
      norm_num
    rw [hsplit]
    linarith [sum_inv_sq_succ_le_one n]

theorem sum_inv_pow_le_two_div {D : ℝ} (hD : 2 ≤ D) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / D ^ j ≤ 2 / D := by
  have hDpos : 0 < D := by linarith
  have hgeom : (1 - 1 / D) * ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / D ^ j =
      1 / D - 1 / D ^ (n + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), mul_add, ih]
      field_simp
      ring
  have hhalf : (1 / 2 : ℝ) ≤ 1 - 1 / D := by
    have : 1 / D ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hD
    linarith
  have hnn : 0 ≤ ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / D ^ j :=
    Finset.sum_nonneg fun _ _ => by positivity
  have h1 : (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / D ^ j ≤ 1 / D := by
    have h2 : (0 : ℝ) ≤ 1 / D ^ (n + 1) := by positivity
    nlinarith
  have : (2 : ℝ) * (1 / D) = 2 / D := by ring
  linarith

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  linarith [Real.exp_one_lt_d9]

private lemma exp_one_le_b {b : ℕ} (hb : 3 ≤ b) : Real.exp 1 ≤ (b : ℝ) := by
  have : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  linarith [exp_one_lt_three]

/-- Exact S01 parameter bundle for fixed `b ≥ 1000` and real `z ≥ b^100`. -/
structure ForestParams (b : ℕ) (z : ℝ) where
  hb : 1000 ≤ b
  hz : (b : ℝ) ^ 100 ≤ z
  h : ℕ
  R : ℕ
  hh_lo : (b : ℝ) ^ 10 * (((h + 1 : ℕ) : ℝ) ^ 6) * (((b ^ 6 : ℕ) : ℝ) ^ h) ≤ z
  hh_hi : z < (b : ℝ) ^ 10 * (((h + 2 : ℕ) : ℝ) ^ 6) * (((b ^ 6 : ℕ) : ℝ) ^ (h + 1))
  hR_eq : R = Nat.floor (z / (((b ^ 6 : ℕ) : ℝ) ^ h))

namespace ForestParams

variable {b : ℕ} {z : ℝ} (P : ForestParams b z)

def m : ℕ := P.R * (b ^ 6) ^ P.h
def r (j : ℕ) : ℕ := P.R * (b ^ 6) ^ (P.h - j)
def K (j : ℕ) : ℕ := P.r j / (b * (j + 1) ^ 2)
def cap (j : ℕ) : ℕ := P.r j / (b ^ 3 * (j + 1) ^ 5)
noncomputable def aReal (j : ℕ) : ℝ := (P.r j : ℝ) / ((b : ℝ) ^ 3 * ((j + 1 : ℕ) : ℝ) ^ 5)
def w (_ : ForestParams b z) (j : ℕ) : ℕ := forestW b j
def g : ℕ := 16 * ∑ j ∈ Finset.Icc 1 P.h, P.r j * P.w j

theorem h_ge_ten : 10 ≤ P.h := by
  by_contra hlt
  have hle : P.h + 1 ≤ 10 := by omega
  have hb' := P.hb
  have h11 : (11 : ℝ) ^ 6 ≤ (b : ℝ) ^ 30 := by
    have : (11 : ℕ) ^ 6 ≤ 1000 ^ 3 := by norm_num
    have h1 : (1000 : ℕ) ^ 3 ≤ 1000 ^ 30 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    have h2 : (1000 : ℕ) ^ 30 ≤ b ^ 30 := Nat.pow_le_pow_left hb' 30
    exact_mod_cast (this.trans h1).trans h2
  have hbd : (b : ℝ) ^ 10 * (((P.h + 2 : ℕ) : ℝ) ^ 6) * (((b ^ 6 : ℕ) : ℝ) ^ (P.h + 1)) ≤
      (b : ℝ) ^ 100 := by
    have hp1 : (((P.h + 2 : ℕ) : ℝ) ^ 6) ≤ (11 : ℝ) ^ 6 := by
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show P.h + 2 ≤ 11 by omega)) 6
    have hD1 : (1 : ℝ) ≤ ((b ^ 6 : ℕ) : ℝ) := by
      exact_mod_cast one_le_pow₀ (show 1 ≤ b by omega)
    have hp2 : (((b ^ 6 : ℕ) : ℝ) ^ (P.h + 1)) ≤ (((b ^ 6 : ℕ) : ℝ) ^ 10) :=
      pow_le_pow_right₀ hD1 hle
    calc (b : ℝ) ^ 10 * (((P.h + 2 : ℕ) : ℝ) ^ 6) * (((b ^ 6 : ℕ) : ℝ) ^ (P.h + 1))
        ≤ (b : ℝ) ^ 10 * (11 : ℝ) ^ 6 * (((b ^ 6 : ℕ) : ℝ) ^ 10) := by
          gcongr
      _ ≤ (b : ℝ) ^ 10 * (b : ℝ) ^ 30 * (b : ℝ) ^ 60 := by
          push_cast
          rw [show ((b : ℝ) ^ 6) ^ 10 = (b : ℝ) ^ 60 by ring]
          gcongr
      _ = (b : ℝ) ^ 100 := by ring
  linarith [P.hh_hi, P.hz]

theorem D_pos : (0 : ℝ) < ((b ^ 6 : ℕ) : ℝ) ^ P.h := by
  have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) P.hb; positivity

theorem R_ge : b ^ 10 * (P.h + 1) ^ 6 ≤ P.R := by
  rw [P.hR_eq]
  apply Nat.le_floor
  rw [le_div_iff₀ P.D_pos]
  exact_mod_cast P.hh_lo

theorem R_lt : P.R < b ^ 16 * (P.h + 2) ^ 6 := by
  rw [P.hR_eq]
  apply (Nat.floor_lt ?_).mpr
  · rw [div_lt_iff₀ P.D_pos]
    calc z < (b : ℝ) ^ 10 * (((P.h + 2 : ℕ) : ℝ) ^ 6) * (((b ^ 6 : ℕ) : ℝ) ^ (P.h + 1)) := P.hh_hi
      _ = ((b ^ 16 * (P.h + 2) ^ 6 : ℕ) : ℝ) * (((b ^ 6 : ℕ) : ℝ) ^ P.h) := by
          push_cast; ring
  · have hb0 : (0 : ℝ) ≤ (b : ℝ) ^ 100 := by positivity
    exact div_nonneg (hb0.trans P.hz) P.D_pos.le

theorem R_pos : 0 < P.R := by
  have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) P.hb
  exact lt_of_lt_of_le (Nat.mul_pos (pow_pos hb0 10) (pow_pos (Nat.succ_pos P.h) 6)) P.R_ge

theorem m_pos : 0 < P.m := by
  have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) P.hb
  exact Nat.mul_pos P.R_pos (pow_pos (pow_pos hb0 6) P.h)

theorem m_le_z : (P.m : ℝ) ≤ z := by
  have h1 : (P.R : ℝ) ≤ z / (((b ^ 6 : ℕ) : ℝ) ^ P.h) := by
    rw [P.hR_eq]
    have hb0 : (0 : ℝ) ≤ (b : ℝ) ^ 100 := by positivity
    exact Nat.floor_le (div_nonneg (hb0.trans P.hz) P.D_pos.le)
  have h2 := (le_div_iff₀ P.D_pos).mp h1
  simpa [m, Nat.cast_mul, Nat.cast_pow] using h2

theorem m_ge : (1 - 1 / (b : ℝ) ^ 10) * z ≤ (P.m : ℝ) := by
  have h1 : z / (((b ^ 6 : ℕ) : ℝ) ^ P.h) - 1 < (P.R : ℝ) := by
    rw [P.hR_eq]; exact Nat.sub_one_lt_floor _
  have hDpos := P.D_pos
  have h2 : z - (((b ^ 6 : ℕ) : ℝ) ^ P.h) < (P.m : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right h1 hDpos
    have : (z / (((b ^ 6 : ℕ) : ℝ) ^ P.h) - 1) * (((b ^ 6 : ℕ) : ℝ) ^ P.h) =
        z - (((b ^ 6 : ℕ) : ℝ) ^ P.h) := by field_simp
    rw [this] at hmul
    simpa [m, Nat.cast_mul, Nat.cast_pow] using hmul
  have hbpos : (0 : ℝ) < (b : ℝ) ^ 10 := by have := P.hb; positivity
  have h3 : (b : ℝ) ^ 10 * (((b ^ 6 : ℕ) : ℝ) ^ P.h) ≤ z := by
    have h1le : (1 : ℝ) ≤ (((P.h + 1 : ℕ) : ℝ) ^ 6) :=
      one_le_pow₀ (by exact_mod_cast Nat.succ_pos P.h)
    have hmul1 : (b : ℝ) ^ 10 * 1 ≤ (b : ℝ) ^ 10 * (((P.h + 1 : ℕ) : ℝ) ^ 6) :=
      mul_le_mul_of_nonneg_left h1le hbpos.le
    have hmul2 := mul_le_mul_of_nonneg_right hmul1 hDpos.le
    linarith [P.hh_lo]
  have h4 : (((b ^ 6 : ℕ) : ℝ) ^ P.h) ≤ z / (b : ℝ) ^ 10 := (le_div_iff₀' hbpos).mpr h3
  have h5 : (1 - 1 / (b : ℝ) ^ 10) * z = z - z / (b : ℝ) ^ 10 := by ring
  linarith

theorem h_le_log_m : (P.h : ℝ) ≤ Real.log (P.m : ℝ) := by
  have hmpos : (0 : ℝ) < (P.m : ℝ) := by exact_mod_cast P.m_pos
  rw [Real.le_log_iff_exp_le hmpos, show Real.exp (P.h : ℝ) = (Real.exp 1) ^ P.h by
    rw [← Real.exp_nat_mul, mul_one]]
  have he : Real.exp 1 ≤ ((b ^ 6 : ℕ) : ℝ) := by
    have := P.hb
    calc Real.exp 1 ≤ (b : ℝ) := exp_one_le_b (by omega)
      _ ≤ ((b ^ 6 : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_self_pow (by norm_num : 6 ≠ 0) b
  calc (Real.exp 1) ^ P.h ≤ (((b ^ 6 : ℕ) : ℝ) ^ P.h) :=
        pow_le_pow_left₀ (Real.exp_pos 1).le he P.h
    _ ≤ (P.m : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_left _ P.R_pos

theorem r_zero : P.r 0 = P.m := rfl
theorem r_top : P.r P.h = P.R := by simp [r]

theorem r_mul_D_pow {j : ℕ} (hj : j ≤ P.h) : P.r j * (b ^ 6) ^ j = P.m := by
  simp only [r, m, mul_assoc, ← pow_add, Nat.sub_add_cancel hj]

theorem r_eq_succ_mul {j : ℕ} (hj : j < P.h) : P.r j = P.r (j + 1) * b ^ 6 := by
  simp only [r, mul_assoc, ← pow_succ, show P.h - (j + 1) + 1 = P.h - j by omega]

theorem r_ge_R (j : ℕ) : P.R ≤ P.r j := by
  have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) P.hb
  exact Nat.le_mul_of_pos_right _ (pow_pos (pow_pos hb0 6) _)

theorem r_pos (j : ℕ) : 0 < P.r j := lt_of_lt_of_le P.R_pos (P.r_ge_R j)

theorem K_ge_nat {j : ℕ} (hjh : j ≤ P.h) : b ^ 9 * (j + 1) ^ 4 ≤ P.K j := by
  unfold K
  have hden : 0 < b * (j + 1) ^ 2 := by have := P.hb; positivity
  rw [Nat.le_div_iff_mul_le hden]
  calc b ^ 9 * (j + 1) ^ 4 * (b * (j + 1) ^ 2) = b ^ 10 * (j + 1) ^ 6 := by ring
    _ ≤ b ^ 10 * (P.h + 1) ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 6)
    _ ≤ P.R := P.R_ge
    _ ≤ P.r j := P.r_ge_R j

theorem K_ge_16 {j : ℕ} (hjh : j ≤ P.h) : 16 ≤ P.K j := by
  have hb' := P.hb
  have h1 : 16 ≤ b ^ 9 * (j + 1) ^ 4 := by
    have : 1000 ≤ b ^ 9 := le_trans hb' (Nat.le_self_pow (by norm_num : 9 ≠ 0) b)
    have : 1 ≤ (j + 1) ^ 4 := one_le_pow₀ (by omega)
    nlinarith
  exact h1.trans (P.K_ge_nat hjh)

theorem K_ge_half {j : ℕ} (hjh : j ≤ P.h) :
    (P.r j : ℝ) / (2 * (b : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 2)) ≤ (P.K j : ℝ) := by
  have hb' := P.hb
  set q : ℕ := b * (j + 1) ^ 2
  have hq : 0 < q := by positivity
  have hK16 := P.K_ge_16 hjh
  have hdiv : P.r j < (P.K j + 1) * q := by
    have := Nat.div_add_mod (P.r j) q
    have := Nat.mod_lt (P.r j) hq
    change P.r j < (P.r j / q + 1) * q
    nlinarith
  have h2K : P.r j ≤ 2 * P.K j * q := by nlinarith
  have h2qr : (0 : ℝ) < 2 * (b : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 2) := by positivity
  rw [div_le_iff₀ h2qr]
  have : (P.r j : ℝ) ≤ (2 * P.K j * q : ℕ) := by exact_mod_cast h2K
  simp only [q, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  linarith

theorem K_le_real (j : ℕ) :
    (P.K j : ℝ) ≤ (P.r j : ℝ) / ((b : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 2)) := by
  have hb' := P.hb
  have hden : (0 : ℝ) < (b : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 2) := by positivity
  rw [le_div_iff₀ hden]
  have hnat : P.K j * (b * (j + 1) ^ 2) ≤ P.r j := Nat.div_mul_le_self _ _
  exact_mod_cast hnat

theorem cap_le_aReal (j : ℕ) : (P.cap j : ℝ) ≤ P.aReal j := by
  have hb' := P.hb
  unfold aReal cap
  have hden : (0 : ℝ) < (b : ℝ) ^ 3 * (((j + 1 : ℕ) : ℝ) ^ 5) := by positivity
  rw [le_div_iff₀ hden]
  exact_mod_cast Nat.div_mul_le_self (P.r j) (b ^ 3 * (j + 1) ^ 5)

theorem aReal_lt_cap_succ (j : ℕ) : P.aReal j < ((P.cap j + 1 : ℕ) : ℝ) := by
  have hb' := P.hb
  unfold aReal cap
  set q := b ^ 3 * (j + 1) ^ 5
  have hq : 0 < q := by positivity
  have hden : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [div_lt_iff₀ (by simpa [q] using hden)]
  have hnat : P.r j < (P.r j / q + 1) * q := by
    have := Nat.div_add_mod (P.r j) q
    have := Nat.mod_lt (P.r j) hq
    nlinarith
  have : (P.r j : ℝ) < ((P.r j / q + 1) * q : ℕ) := by exact_mod_cast hnat
  simpa [q, Nat.cast_mul, Nat.cast_add, Nat.cast_pow] using this

theorem cap_div_K_le {j : ℕ} (hjh : j ≤ P.h) :
    (P.cap j : ℝ) / (P.K j : ℝ) ≤ 2 / ((b : ℝ) ^ 2 * (((j + 1 : ℕ) : ℝ) ^ 3)) := by
  have hb' := P.hb
  have hKpos : (0 : ℝ) < (P.K j : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (P.K_ge_16 hjh)
  have hrpos : (0 : ℝ) < (P.r j : ℝ) := by exact_mod_cast P.r_pos j
  have hKh := P.K_ge_half hjh
  have hca := P.cap_le_aReal j
  unfold aReal at hca
  rw [div_le_iff₀ hKpos]
  have h1 : (P.cap j : ℝ) ≤ (P.r j : ℝ) / ((b : ℝ) ^ 3 * (((j + 1 : ℕ) : ℝ) ^ 5)) := hca
  have h2 : (P.r j : ℝ) / ((b : ℝ) ^ 3 * (((j + 1 : ℕ) : ℝ) ^ 5)) =
      2 / ((b : ℝ) ^ 2 * (((j + 1 : ℕ) : ℝ) ^ 3)) *
        ((P.r j : ℝ) / (2 * (b : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 2))) := by
    field_simp
  have h3 : 2 / ((b : ℝ) ^ 2 * (((j + 1 : ℕ) : ℝ) ^ 3)) *
        ((P.r j : ℝ) / (2 * (b : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 2))) ≤
      2 / ((b : ℝ) ^ 2 * (((j + 1 : ℕ) : ℝ) ^ 3)) * (P.K j : ℝ) :=
    mul_le_mul_of_nonneg_left hKh (by positivity)
  linarith

theorem cap_lt_K {j : ℕ} (hjh : j ≤ P.h) : P.cap j < P.K j := by
  have hb' := P.hb
  have hKpos : (0 : ℝ) < (P.K j : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (P.K_ge_16 hjh)
  have h := P.cap_div_K_le hjh
  have hlt : 2 / ((b : ℝ) ^ 2 * (((j + 1 : ℕ) : ℝ) ^ 3)) < 1 := by
    rw [div_lt_one (by positivity)]
    have : (1000 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb'
    have : (1 : ℝ) ≤ (((j + 1 : ℕ) : ℝ) ^ 3) := one_le_pow₀ (by exact_mod_cast Nat.succ_pos j)
    nlinarith
  have : (P.cap j : ℝ) < (P.K j : ℝ) := (div_lt_one hKpos).mp (h.trans_lt hlt)
  exact_mod_cast this

theorem hall_small {j : ℕ} (hjh : j ≤ P.h) :
    Real.exp 2 * 2 ^ 16 * (P.r j : ℝ) / (P.K j : ℝ) *
      ((P.cap j : ℝ) / (P.K j : ℝ)) ^ 6 ≤ 1 / 4 := by
  have hb' := P.hb
  have hKpos : (0 : ℝ) < (P.K j : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (P.K_ge_16 hjh)
  have hrK : (P.r j : ℝ) / (P.K j : ℝ) ≤ 2 * (b : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 2) := by
    have hKh := P.K_ge_half hjh
    rw [div_le_iff₀ hKpos]
    rw [div_le_iff₀ (by positivity)] at hKh
    linarith
  have hcK := P.cap_div_K_le hjh
  have hexp2 : Real.exp 2 ≤ 9 := by
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have he := exp_one_lt_three
    have hep := (Real.exp_pos 1).le
    nlinarith
  have hstep : Real.exp 2 * 2 ^ 16 * ((P.r j : ℝ) / (P.K j : ℝ)) *
        ((P.cap j : ℝ) / (P.K j : ℝ)) ^ 6 ≤
      9 * 2 ^ 16 * (2 * (b : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 2)) *
        (2 / ((b : ℝ) ^ 2 * (((j + 1 : ℕ) : ℝ) ^ 3))) ^ 6 := by
    gcongr
  have hsimp : 9 * 2 ^ 16 * (2 * (b : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 2)) *
        (2 / ((b : ℝ) ^ 2 * (((j + 1 : ℕ) : ℝ) ^ 3))) ^ 6 =
      75497472 / ((b : ℝ) ^ 11 * (((j + 1 : ℕ) : ℝ) ^ 16)) := by
    field_simp; ring
  have hsmall : 75497472 / ((b : ℝ) ^ 11 * (((j + 1 : ℕ) : ℝ) ^ 16)) ≤ (1 / 4 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hb11 : (1000 : ℝ) ^ 11 ≤ (b : ℝ) ^ 11 :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hb') 11
    have hj16 : (1 : ℝ) ≤ (((j + 1 : ℕ) : ℝ) ^ 16) :=
      one_le_pow₀ (by exact_mod_cast Nat.succ_pos j)
    nlinarith
  rw [mul_div_assoc]
  linarith

theorem g_ge : 16 * (P.m : ℝ) / (b : ℝ) ^ 6 ≤ (P.g : ℝ) := by
  have hb' := P.hb
  have hh := P.h_ge_ten
  have hmem : 1 ∈ Finset.Icc 1 P.h := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hterm : P.r 1 * P.w 1 ≤ ∑ j ∈ Finset.Icc 1 P.h, P.r j * P.w j :=
    Finset.single_le_sum (f := fun j => P.r j * P.w j) (fun _ _ => Nat.zero_le _) hmem
  have hw1 : P.w 1 = 1 := by simp [w, forestW]
  have hr1 : P.r 1 * b ^ 6 = P.m := by simpa using P.r_mul_D_pow (show 1 ≤ P.h by omega)
  have hg : 16 * P.m ≤ P.g * b ^ 6 := by
    unfold g; rw [hw1, mul_one] at hterm
    calc 16 * P.m = 16 * (P.r 1 * b ^ 6) := by rw [hr1]
      _ ≤ 16 * ((∑ j ∈ Finset.Icc 1 P.h, P.r j * P.w j) * b ^ 6) :=
          Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right _ hterm)
      _ = (16 * ∑ j ∈ Finset.Icc 1 P.h, P.r j * P.w j) * b ^ 6 := by ring
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast hg

theorem g_le : (P.g : ℝ) ≤ 64 * (P.m : ℝ) / (b : ℝ) ^ 6 := by
  have hb' := P.hb
  set D : ℝ := (b : ℝ) ^ 6
  have hD : 2 ≤ D := by
    have : (1000 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb'
    have : (1000 : ℝ) ^ 6 ≤ D := pow_le_pow_left₀ (by norm_num) this 6
    linarith
  have hterm : ∀ j ∈ Finset.Icc 1 P.h,
      (P.r j : ℝ) * (P.w j : ℝ) ≤
        (P.m : ℝ) / D * (1 / (j : ℝ) ^ 2) + (P.m : ℝ) * (1 / D ^ j) := by
    intro j hj
    obtain ⟨hj1, hjh⟩ := Finset.mem_Icc.mp hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hw := forestW_succ_real_le b k
    have hrm : (P.r (k + 1) : ℝ) * D ^ (k + 1) = (P.m : ℝ) := by
      have := P.r_mul_D_pow hjh
      simpa [D, Nat.cast_mul, Nat.cast_pow] using congrArg (Nat.cast : ℕ → ℝ) this
    have hrk : (P.r (k + 1) : ℝ) * D ^ k = (P.m : ℝ) / D := by
      rw [eq_div_iff (by linarith)]
      rw [mul_assoc, ← pow_succ]
      exact hrm
    have hrD : (P.r (k + 1) : ℝ) = (P.m : ℝ) / D ^ (k + 1) := by
      rw [eq_div_iff (by positivity)]
      exact hrm
    have hw' : (P.w (k + 1) : ℝ) ≤ D ^ k / (((k + 1 : ℕ) : ℝ) ^ 2) + 1 := by
      simpa [w, D, Nat.cast_pow] using hw
    calc (P.r (k + 1) : ℝ) * (P.w (k + 1) : ℝ)
        ≤ (P.r (k + 1) : ℝ) * (D ^ k / (((k + 1 : ℕ) : ℝ) ^ 2) + 1) :=
          mul_le_mul_of_nonneg_left hw' (by positivity)
      _ = ((P.r (k + 1) : ℝ) * D ^ k) / (((k + 1 : ℕ) : ℝ) ^ 2) + (P.r (k + 1) : ℝ) := by ring
      _ = (P.m : ℝ) / D * (1 / (((k + 1 : ℕ) : ℝ) ^ 2)) + (P.m : ℝ) * (1 / D ^ (k + 1)) := by
          rw [hrk, hrD]; ring
  have hsum : (∑ j ∈ Finset.Icc 1 P.h, (P.r j : ℝ) * (P.w j : ℝ)) ≤ 4 * (P.m : ℝ) / D := by
    calc (∑ j ∈ Finset.Icc 1 P.h, (P.r j : ℝ) * (P.w j : ℝ))
        ≤ ∑ j ∈ Finset.Icc 1 P.h,
            ((P.m : ℝ) / D * (1 / (j : ℝ) ^ 2) + (P.m : ℝ) * (1 / D ^ j)) :=
          Finset.sum_le_sum hterm
      _ = (P.m : ℝ) / D * (∑ j ∈ Finset.Icc 1 P.h, (1 : ℝ) / (j : ℝ) ^ 2) +
          (P.m : ℝ) * (∑ j ∈ Finset.Icc 1 P.h, (1 : ℝ) / D ^ j) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (P.m : ℝ) / D * 2 + (P.m : ℝ) * (2 / D) := by
          have := sum_inv_sq_le_two P.h
          have := sum_inv_pow_le_two_div hD P.h
          gcongr
      _ = 4 * (P.m : ℝ) / D := by ring
  have hgcast : (P.g : ℝ) = 16 * ∑ j ∈ Finset.Icc 1 P.h, (P.r j : ℝ) * (P.w j : ℝ) := by
    simp [g, Nat.cast_mul, Nat.cast_sum]
  rw [hgcast]
  change 16 * _ ≤ 64 * (P.m : ℝ) / D
  have : 16 * (4 * (P.m : ℝ) / D) = 64 * (P.m : ℝ) / D := by ring
  linarith

theorem sum_K_mul_D_pow_le_real :
    ((∑ j ∈ Finset.Icc 1 P.h, P.K j * (b ^ 6) ^ j : ℕ) : ℝ) ≤ (P.m : ℝ) / (b : ℝ) := by
  have hb' := P.hb
  rw [Nat.cast_sum]
  simp only [Nat.cast_mul, Nat.cast_pow (b ^ 6)]
  calc ∑ j ∈ Finset.Icc 1 P.h, (P.K j : ℝ) * (((b ^ 6 : ℕ) : ℝ) ^ j)
      ≤ ∑ j ∈ Finset.Icc 1 P.h, (P.m : ℝ) / (b : ℝ) * (1 / (((j + 1 : ℕ) : ℝ) ^ 2)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjh := (Finset.mem_Icc.mp hj).2
        have hK := P.K_le_real j
        have hrm : (P.r j : ℝ) * (((b ^ 6 : ℕ) : ℝ) ^ j) = (P.m : ℝ) := by
          exact_mod_cast P.r_mul_D_pow hjh
        calc (P.K j : ℝ) * (((b ^ 6 : ℕ) : ℝ) ^ j)
            ≤ (P.r j : ℝ) / ((b : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 2)) * (((b ^ 6 : ℕ) : ℝ) ^ j) :=
              mul_le_mul_of_nonneg_right hK (by positivity)
          _ = ((P.r j : ℝ) * (((b ^ 6 : ℕ) : ℝ) ^ j)) / (b : ℝ) *
                (1 / (((j + 1 : ℕ) : ℝ) ^ 2)) := by ring
          _ = (P.m : ℝ) / (b : ℝ) * (1 / (((j + 1 : ℕ) : ℝ) ^ 2)) := by rw [hrm]
    _ = (P.m : ℝ) / (b : ℝ) * ∑ j ∈ Finset.Icc 1 P.h, (1 : ℝ) / (((j + 1 : ℕ) : ℝ) ^ 2) := by
        rw [← Finset.mul_sum]
    _ ≤ (P.m : ℝ) / (b : ℝ) * 1 := by
        exact mul_le_mul_of_nonneg_left (sum_inv_sq_succ_le_one P.h) (by positivity)
    _ = (P.m : ℝ) / (b : ℝ) := mul_one _

theorem sum_K_mul_D_pow_le_nat :
    (∑ j ∈ Finset.Icc 1 P.h, P.K j * (b ^ 6) ^ j) * b ≤ P.m := by
  have hb' := P.hb
  have h := (le_div_iff₀ (by positivity : (0 : ℝ) < (b : ℝ))).mp P.sum_K_mul_D_pow_le_real
  exact_mod_cast h

theorem aReal_succ_eq {j : ℕ} (hj : j < P.h) :
    P.aReal (j + 1) = (P.r j : ℝ) / ((b : ℝ) ^ 9 * (((j + 2 : ℕ) : ℝ) ^ 5)) := by
  have hb' := P.hb
  have hreq : (P.r j : ℝ) = (P.r (j + 1) : ℝ) * (b : ℝ) ^ 6 := by
    exact_mod_cast P.r_eq_succ_mul hj
  unfold aReal
  rw [hreq, show j + 1 + 1 = j + 2 by omega]
  field_simp

theorem node_unavail_base {j : ℕ} :
    (2 : ℝ) ^ 16 * (1 / (b : ℝ) ^ 39) ^ (8 * P.w j) ≤ (1 / (b : ℝ) ^ 39) ^ (P.w j) := by
  have hb' := P.hb
  have hw1 : 1 ≤ P.w j := forestW_pos b j (by omega)
  have hsplit : (1 / (b : ℝ) ^ 39) ^ (8 * P.w j) =
      (1 / (b : ℝ) ^ 39) ^ (7 * P.w j) * (1 / (b : ℝ) ^ 39) ^ (P.w j) := by
    rw [← pow_add, show 7 * P.w j + P.w j = 8 * P.w j by omega]
  rw [hsplit, ← mul_assoc]
  apply mul_le_of_le_one_left (by positivity)
  have h1 : (1 / (b : ℝ) ^ 39) ^ (7 * P.w j) ≤ (1 / (b : ℝ) ^ 39) ^ 1 := by
    apply pow_le_pow_of_le_one (by positivity) _ (by omega)
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ b by omega))
  have h2 : (2 : ℝ) ^ 16 ≤ (b : ℝ) ^ 39 := by
    have : (1000 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb'
    have : (1000 : ℝ) ^ 39 ≤ (b : ℝ) ^ 39 := pow_le_pow_left₀ (by norm_num) this 39
    linarith [show (2 : ℝ) ^ 16 ≤ (1000 : ℝ) ^ 39 by norm_num]
  have h3 : (2 : ℝ) ^ 16 * (1 / (b : ℝ) ^ 39) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]; exact h2
  nlinarith

theorem inv_b39_pow_le_exp_neg (P : ForestParams b z) (k : ℕ) :
    (1 / (b : ℝ) ^ 39) ^ k ≤ Real.exp (-(k : ℝ)) := by
  have hb' := P.hb
  have h1 : 1 / (b : ℝ) ^ 39 ≤ Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div, one_div_le_one_div (by positivity) (Real.exp_pos 1)]
    exact (exp_one_le_b (b := b) (by omega)).trans
      (by exact_mod_cast Nat.le_self_pow (by norm_num : 39 ≠ 0) b)
  calc (1 / (b : ℝ) ^ 39) ^ k ≤ (Real.exp (-1)) ^ k := pow_le_pow_left₀ (by positivity) h1 k
    _ = Real.exp (-(k : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf

theorem level_tail_base (j : ℕ) :
    Real.exp 1 * (b : ℝ) ^ 9 * (((j + 2 : ℕ) : ℝ) ^ 5) *
      (1 / (b : ℝ) ^ 39) ^ (P.w j) ≤ Real.exp (-(P.w j : ℝ)) := by
  have hb' := P.hb
  have hw_max : max 1 j ≤ P.w j := forestW_ge_max b j (by omega)
  have hw1 : 1 ≤ P.w j := le_trans (le_max_left _ _) hw_max
  have hj2 : j + 2 ≤ 3 * P.w j := by omega
  have hw_pow5 : (P.w j : ℝ) ^ 5 ≤ (b : ℝ) ^ (5 * P.w j) := by
    have hwb : (P.w j : ℝ) ≤ Real.exp (P.w j : ℝ) := by linarith [Real.add_one_le_exp (P.w j : ℝ)]
    have heb : Real.exp (P.w j : ℝ) ≤ (b : ℝ) ^ (P.w j) := by
      rw [show Real.exp (P.w j : ℝ) = (Real.exp 1) ^ P.w j by rw [← Real.exp_nat_mul, mul_one]]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (exp_one_le_b (by omega)) _
    calc (P.w j : ℝ) ^ 5 ≤ ((b : ℝ) ^ (P.w j)) ^ 5 := pow_le_pow_left₀ (by positivity) (hwb.trans heb) 5
      _ = (b : ℝ) ^ (5 * P.w j) := by rw [← pow_mul, mul_comm]
  have hexpw : Real.exp (P.w j : ℝ) ≤ (b : ℝ) ^ (P.w j) := by
    rw [show Real.exp (P.w j : ℝ) = (Real.exp 1) ^ P.w j by rw [← Real.exp_nat_mul, mul_one]]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (exp_one_le_b (by omega)) _
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  have h1 : Real.exp 1 ≤ 3 := exp_one_lt_three.le
  have h2 : (((j + 2 : ℕ) : ℝ) ^ 5) ≤ 243 * (b : ℝ) ^ (5 * P.w j) := by
    calc (((j + 2 : ℕ) : ℝ) ^ 5) ≤ (3 * (P.w j : ℝ)) ^ 5 :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast hj2) 5
      _ = 243 * (P.w j : ℝ) ^ 5 := by ring
      _ ≤ 243 * (b : ℝ) ^ (5 * P.w j) := by linarith
  have h729 : (729 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 729 ≤ b by omega)
  have hnum : Real.exp 1 * (b : ℝ) ^ 9 * (((j + 2 : ℕ) : ℝ) ^ 5) * Real.exp (P.w j : ℝ) ≤
      (b : ℝ) ^ (10 + 6 * P.w j) := by
    calc Real.exp 1 * (b : ℝ) ^ 9 * (((j + 2 : ℕ) : ℝ) ^ 5) * Real.exp (P.w j : ℝ)
        ≤ 3 * (b : ℝ) ^ 9 * (243 * (b : ℝ) ^ (5 * P.w j)) * (b : ℝ) ^ (P.w j) := by gcongr
      _ = 729 * (b : ℝ) ^ (9 + 6 * P.w j) := by ring
      _ ≤ (b : ℝ) * (b : ℝ) ^ (9 + 6 * P.w j) := by gcongr
      _ = (b : ℝ) ^ (10 + 6 * P.w j) := by ring
  have hexp_le : 10 + 6 * P.w j ≤ 39 * P.w j := by omega
  have hpow : (b : ℝ) ^ (10 + 6 * P.w j) ≤ (b : ℝ) ^ (39 * P.w j) :=
    pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ b by omega)) hexp_le
  have hrewrite : (1 / (b : ℝ) ^ 39) ^ (P.w j) = 1 / (b : ℝ) ^ (39 * P.w j) := by
    rw [one_div_pow, ← pow_mul]
  rw [hrewrite, show ∀ a c d : ℝ, a * (1 / c) * d = a * d / c by intros; ring,
    div_le_one (by positivity)]
  exact hnum.trans hpow

theorem aReal_succ_mul_w_ge {j : ℕ} (hj : j < P.h) :
    (P.m : ℝ) / ((b : ℝ) ^ 15 * (((P.h + 2 : ℕ) : ℝ) ^ 7)) ≤ P.aReal (j + 1) * (P.w j : ℝ) := by
  have hb' := P.hb
  rw [P.aReal_succ_eq hj]
  have hrw : (P.m : ℝ) / ((b : ℝ) ^ 6 * (((P.h + 2 : ℕ) : ℝ) ^ 2)) ≤ (P.r j : ℝ) * (P.w j : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    cases j with
    | zero =>
      rw [P.r_zero]
      have hw0 : P.w 0 = 1 := rfl
      rw [hw0, Nat.cast_one, mul_one]
      have hb0 : 0 < b := by omega
      have : (1 : ℝ) ≤ (b : ℝ) ^ 6 * (((P.h + 2 : ℕ) : ℝ) ^ 2) := by
        exact_mod_cast Nat.succ_le_of_lt (show 0 < b ^ 6 * (P.h + 2) ^ 2 by positivity)
      nlinarith
    | succ k =>
      have hw := forestW_succ_mul_sq_ge b k
      have hrm := P.r_mul_D_pow (show k + 1 ≤ P.h by omega)
      have hnat : P.m ≤ P.r (k + 1) * P.w (k + 1) * (b ^ 6 * (k + 1) ^ 2) := by
        rw [← hrm]
        calc P.r (k + 1) * (b ^ 6) ^ (k + 1)
            = P.r (k + 1) * (b ^ 6) ^ k * b ^ 6 := by ring
          _ ≤ P.r (k + 1) * (forestW b (k + 1) * (k + 1) ^ 2) * b ^ 6 := by gcongr
          _ = P.r (k + 1) * P.w (k + 1) * (b ^ 6 * (k + 1) ^ 2) := by dsimp [w]; ring
      have hnat2 : P.m ≤ P.r (k + 1) * P.w (k + 1) * (b ^ 6 * (P.h + 2) ^ 2) :=
        hnat.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)))
      exact_mod_cast hnat2
  have hjh : (((j + 2 : ℕ) : ℝ) ^ 5) ≤ (((P.h + 2 : ℕ) : ℝ) ^ 5) :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show j + 2 ≤ P.h + 2 by omega)) 5
  calc (P.m : ℝ) / ((b : ℝ) ^ 15 * (((P.h + 2 : ℕ) : ℝ) ^ 7))
      = ((P.m : ℝ) / ((b : ℝ) ^ 6 * (((P.h + 2 : ℕ) : ℝ) ^ 2))) /
          ((b : ℝ) ^ 9 * (((P.h + 2 : ℕ) : ℝ) ^ 5)) := by ring
    _ ≤ ((P.r j : ℝ) * (P.w j : ℝ)) / ((b : ℝ) ^ 9 * (((j + 2 : ℕ) : ℝ) ^ 5)) := by
        gcongr
    _ = (P.r j : ℝ) / ((b : ℝ) ^ 9 * (((j + 2 : ℕ) : ℝ) ^ 5)) * (P.w j : ℝ) := by ring

theorem w_top_ge :
    (P.m : ℝ) / ((b : ℝ) ^ 22 * (((P.h + 2 : ℕ) : ℝ) ^ 8)) ≤ (P.w P.h : ℝ) := by
  have hb' := P.hb
  have hh := P.h_ge_ten
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : P.h ≠ 0)
  have hw := forestW_succ_mul_sq_ge b k
  change (b ^ 6) ^ k ≤ forestW b k.succ * k.succ ^ 2 at hw
  rw [← hk] at hw
  have hnat : P.m ≤ P.R * P.w P.h * (b ^ 6 * P.h ^ 2) := by
    unfold m
    conv_lhs => rw [hk, pow_succ]
    calc P.R * ((b ^ 6) ^ k * b ^ 6)
        = P.R * (b ^ 6) ^ k * b ^ 6 := by ring
      _ ≤ P.R * (forestW b P.h * P.h ^ 2) * b ^ 6 := by
          gcongr
      _ = P.R * P.w P.h * (b ^ 6 * P.h ^ 2) := by dsimp [w]; ring
  have hR := P.R_lt.le
  have hnat2 : P.m ≤ P.w P.h * (b ^ 22 * (P.h + 2) ^ 8) := by
    calc P.m ≤ P.R * P.w P.h * (b ^ 6 * P.h ^ 2) := hnat
      _ ≤ (b ^ 16 * (P.h + 2) ^ 6) * P.w P.h * (b ^ 6 * (P.h + 2) ^ 2) := by gcongr; omega
      _ = P.w P.h * (b ^ 22 * (P.h + 2) ^ 8) := by ring
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast hnat2

private lemma pow_1000_ge_add_two_18 (h : ℕ) (hh : 10 ≤ h) : (h + 2) ^ 18 ≤ 1000 ^ h := by
  induction h with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 9
    · subst hn
      calc (9 + 1 + 2) ^ 18 = (12 ^ 3) ^ 6 := by ring
        _ ≤ 1000 ^ 9 := by
            calc (12 ^ 3) ^ 6 = ((12 ^ 3) ^ 2) ^ 3 := by ring
              _ ≤ (1000 ^ 3) ^ 3 := by
                  apply Nat.pow_le_pow_left; norm_num
              _ = 1000 ^ 9 := by ring
        _ ≤ 1000 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    · have ih' := ih (by omega)
      have h13 : 13 ^ 18 ≤ 1000 * 12 ^ 18 := by
        have h9 : 13 ^ 9 ≤ 30 * 12 ^ 9 := by
          have h3 : 13 ^ 3 ≤ 3 * 12 ^ 3 := by norm_num
          calc 13 ^ 9 = (13 ^ 3) ^ 3 := by ring
            _ ≤ (3 * 12 ^ 3) ^ 3 := Nat.pow_le_pow_left h3 3
            _ = 27 * 12 ^ 9 := by ring
            _ ≤ 30 * 12 ^ 9 := by omega
        calc 13 ^ 18 = (13 ^ 9) ^ 2 := by ring
          _ ≤ (30 * 12 ^ 9) ^ 2 := Nat.pow_le_pow_left h9 2
          _ = 900 * 12 ^ 18 := by ring
          _ ≤ 1000 * 12 ^ 18 := by omega
      have hmul : (n + 1 + 2) ^ 18 * 12 ^ 18 ≤ 1000 * (n + 2) ^ 18 * 12 ^ 18 := by
        calc (n + 1 + 2) ^ 18 * 12 ^ 18
            = ((n + 3) * 12) ^ 18 := by ring
          _ ≤ (13 * (n + 2)) ^ 18 := Nat.pow_le_pow_left (by omega) 18
          _ = 13 ^ 18 * (n + 2) ^ 18 := by ring
          _ ≤ (1000 * 12 ^ 18) * (n + 2) ^ 18 := Nat.mul_le_mul_right _ h13
          _ = 1000 * (n + 2) ^ 18 * 12 ^ 18 := by ring
      have hdrop : (n + 1 + 2) ^ 18 ≤ 1000 * (n + 2) ^ 18 :=
        Nat.le_of_mul_le_mul_right hmul (by positivity)
      calc (n + 1 + 2) ^ 18 ≤ 1000 * (n + 2) ^ 18 := hdrop
        _ ≤ 1000 * 1000 ^ n := Nat.mul_le_mul_left 1000 ih'
        _ = 1000 ^ (n + 1) := by ring

theorem tail_sum_le :
    (P.h : ℝ) * Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 15 * (((P.h + 2 : ℕ) : ℝ) ^ 7))) +
      (P.R : ℝ) * Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 22 * (((P.h + 2 : ℕ) : ℝ) ^ 8))) ≤
      Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 30 * (((P.h + 2 : ℕ) : ℝ) ^ 12))) := by
  have hb' := P.hb
  have hh := P.h_ge_ten
  set X : ℝ := (P.m : ℝ) / ((b : ℝ) ^ 30 * (((P.h + 2 : ℕ) : ℝ) ^ 12))
  have hX1 : 2 * X ≤ (P.m : ℝ) / ((b : ℝ) ^ 15 * (((P.h + 2 : ℕ) : ℝ) ^ 7)) := by
    simp only [X]
    rw [show 2 * ((P.m : ℝ) / ((b : ℝ) ^ 30 * (((P.h + 2 : ℕ) : ℝ) ^ 12))) =
        (P.m : ℝ) / ((b : ℝ) ^ 15 * (((P.h + 2 : ℕ) : ℝ) ^ 7)) *
          (2 / ((b : ℝ) ^ 15 * (((P.h + 2 : ℕ) : ℝ) ^ 5))) by field_simp]
    apply mul_le_of_le_one_right (by positivity)
    rw [div_le_one (by positivity)]
    have : (1000 : ℝ) ≤ (b : ℝ) ^ 15 := by
      exact_mod_cast le_trans hb' (Nat.le_self_pow (by norm_num : 15 ≠ 0) b)
    have : (1 : ℝ) ≤ (((P.h + 2 : ℕ) : ℝ) ^ 5) := one_le_pow₀ (by exact_mod_cast (show 1 ≤ P.h + 2 by omega))
    nlinarith
  have hX2 : 2 * X ≤ (P.m : ℝ) / ((b : ℝ) ^ 22 * (((P.h + 2 : ℕ) : ℝ) ^ 8)) := by
    simp only [X]
    rw [show 2 * ((P.m : ℝ) / ((b : ℝ) ^ 30 * (((P.h + 2 : ℕ) : ℝ) ^ 12))) =
        (P.m : ℝ) / ((b : ℝ) ^ 22 * (((P.h + 2 : ℕ) : ℝ) ^ 8)) *
          (2 / ((b : ℝ) ^ 8 * (((P.h + 2 : ℕ) : ℝ) ^ 4))) by field_simp]
    apply mul_le_of_le_one_right (by positivity)
    rw [div_le_one (by positivity)]
    have : (1000 : ℝ) ≤ (b : ℝ) ^ 8 := by
      exact_mod_cast le_trans hb' (Nat.le_self_pow (by norm_num : 8 ≠ 0) b)
    have : (1 : ℝ) ≤ (((P.h + 2 : ℕ) : ℝ) ^ 4) := one_le_pow₀ (by exact_mod_cast (show 1 ≤ P.h + 2 by omega))
    nlinarith
  have hpref_nat : (P.h + P.R) * (b ^ 30 * (P.h + 2) ^ 12) ≤ P.m := by
    have hR := P.R_lt.le
    have hh_le_R : P.h ≤ b ^ 16 * (P.h + 2) ^ 6 := by
      have : P.h ≤ (P.h + 2) ^ 6 := le_trans (by omega) (Nat.le_self_pow (by norm_num : 6 ≠ 0) (P.h + 2))
      have : 1 ≤ b ^ 16 := one_le_pow₀ (by omega)
      nlinarith
    have hsum : P.h + P.R ≤ 2 * b ^ 16 * (P.h + 2) ^ 6 := by linarith
    have h18 : (P.h + 2) ^ 18 ≤ b ^ P.h :=
      (pow_1000_ge_add_two_18 P.h hh).trans (Nat.pow_le_pow_left hb' P.h)
    have hpow : 2 * b ^ 36 * b ^ P.h ≤ (b ^ 6) ^ P.h := by
      have h2b : 2 ≤ b := by omega
      have h6h : 37 + P.h ≤ 6 * P.h := by omega
      calc 2 * b ^ 36 * b ^ P.h ≤ b * b ^ 36 * b ^ P.h := by gcongr
        _ = b ^ (37 + P.h) := by ring
        _ ≤ b ^ (6 * P.h) := Nat.pow_le_pow_right (by omega) h6h
        _ = (b ^ 6) ^ P.h := by rw [pow_mul]
    calc (P.h + P.R) * (b ^ 30 * (P.h + 2) ^ 12)
        ≤ (2 * b ^ 16 * (P.h + 2) ^ 6) * (b ^ 30 * (P.h + 2) ^ 12) := Nat.mul_le_mul_right _ hsum
      _ = b ^ 10 * (2 * b ^ 36 * (P.h + 2) ^ 18) := by ring
      _ ≤ b ^ 10 * (2 * b ^ 36 * b ^ P.h) := by gcongr
      _ ≤ (b ^ 10 * (P.h + 1) ^ 6) * (b ^ 6) ^ P.h := by
          have : 1 ≤ (P.h + 1) ^ 6 := one_le_pow₀ (by omega)
          have h1 : b ^ 10 * (2 * b ^ 36 * b ^ P.h) ≤ b ^ 10 * (b ^ 6) ^ P.h :=
            Nat.mul_le_mul_left _ hpow
          have h2 : b ^ 10 ≤ b ^ 10 * (P.h + 1) ^ 6 := Nat.le_mul_of_pos_right _ (by omega)
          exact h1.trans (Nat.mul_le_mul_right _ h2)
      _ ≤ P.R * (b ^ 6) ^ P.h := Nat.mul_le_mul_right _ P.R_ge
  have hpref : (P.h : ℝ) + (P.R : ℝ) ≤ X := by
    simp only [X]
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast hpref_nat
  have hexpX : (P.h : ℝ) + (P.R : ℝ) ≤ Real.exp X := by
    linarith [Real.add_one_le_exp X]
  have he1 : Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 15 * (((P.h + 2 : ℕ) : ℝ) ^ 7))) ≤
      Real.exp (-(2 * X)) := by
    apply Real.exp_le_exp.mpr; rw [neg_div]; linarith
  have he2 : Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 22 * (((P.h + 2 : ℕ) : ℝ) ^ 8))) ≤
      Real.exp (-(2 * X)) := by
    apply Real.exp_le_exp.mpr; rw [neg_div]; linarith
  calc (P.h : ℝ) * Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 15 * (((P.h + 2 : ℕ) : ℝ) ^ 7))) +
        (P.R : ℝ) * Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 22 * (((P.h + 2 : ℕ) : ℝ) ^ 8)))
      ≤ ((P.h : ℝ) + (P.R : ℝ)) * Real.exp (-(2 * X)) := by nlinarith
    _ ≤ Real.exp X * Real.exp (-(2 * X)) := mul_le_mul_of_nonneg_right hexpX (Real.exp_pos _).le
    _ = Real.exp (-X) := by rw [← Real.exp_add]; ring_nf
    _ = Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 30 * (((P.h + 2 : ℕ) : ℝ) ^ 12))) := by
        simp only [X, neg_div]

end ForestParams

/-- S01 main constructor: for every `b ≥ 1000` and real `z ≥ b^100`, produces valid `ForestParams`. -/
noncomputable def buildForestParams (b : ℕ) (z : ℝ) (hb : 1000 ≤ b) (hz : (b : ℝ) ^ 100 ≤ z) :
    ForestParams b z := by
  let N : ℕ := Nat.floor z + 2
  let pred : ℕ → Prop := fun h =>
    (b : ℝ) ^ 10 * (((h + 1 : ℕ) : ℝ) ^ 6) * (((b ^ 6 : ℕ) : ℝ) ^ h) ≤ z
  classical
  let S : Finset ℕ := (Finset.range N).filter pred
  have h0_mem : 0 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    simp only [pred, zero_add, Nat.cast_one, one_pow, mul_one, pow_zero]
    exact (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ b by omega)) (by norm_num : 10 ≤ 100)).trans hz
  let h := S.max' ⟨0, h0_mem⟩
  have hh_mem : h ∈ S := Finset.max'_mem S ⟨0, h0_mem⟩
  have hh_lo : pred h := (Finset.mem_filter.mp hh_mem).2
  exact
    { hb := hb
      hz := hz
      h := h
      R := Nat.floor (z / (((b ^ 6 : ℕ) : ℝ) ^ h))
      hh_lo := hh_lo
      hh_hi := by
        by_contra hle
        push Not at hle
        have hlt_pow : h + 1 < 2 ^ (h + 1) := Nat.lt_two_pow_self
        have hD2 : 2 ≤ b ^ 6 := by
          calc 2 ≤ b := by omega
            _ ≤ b ^ 6 := Nat.le_self_pow (by norm_num : 6 ≠ 0) b
        have hle_z : ((h + 1 : ℕ) : ℝ) ≤ z := by
          calc ((h + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (h + 1) := by exact_mod_cast hlt_pow.le
            _ ≤ (((b ^ 6 : ℕ) : ℝ) ^ (h + 1)) :=
                pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hD2) _
            _ ≤ (b : ℝ) ^ 10 * (((h + 2 : ℕ) : ℝ) ^ 6) * (((b ^ 6 : ℕ) : ℝ) ^ (h + 1)) := by
                apply le_mul_of_one_le_left (by positivity)
                have hb0 : 0 < b := by omega
                exact_mod_cast Nat.succ_le_of_lt (show 0 < b ^ 10 * (h + 2) ^ 6 by positivity)
            _ ≤ z := hle
        have hlt_N : h + 1 < N := by
          have := Nat.le_floor hle_z
          omega
        have hmem1 : h + 1 ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_N, hle⟩
        have hle_max := Finset.le_max' S (h + 1) hmem1
        omega
      hR_eq := rfl }

end JSP496
