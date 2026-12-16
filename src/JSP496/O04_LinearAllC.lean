module

public import JSP496.I04_InnerPin
public import JSP496.O01_OuterParams
public import JSP496.O02_WordGraph
public import JSP496.O03_AntiTransversal
public import JSP496.G04_LeafCoverage
public import JSP496.Twins

@[expose] public section

/- O04: Linear clique-transversal construction at every prescribed MIS density `c ∈ (0, 1)`
   (`LINEAR-TRANSVERSALS.md` §Assembly). Combines `O01_outer_grid_of_I04`, `I04_inner_pin`,
   `O02_mis_lower`, `O03_exists_avoiding_mis`, `G03`, `G04`, and `B03_pad_to_larger`. -/

namespace JSP496

open Filter
open scoped BigOperators

attribute [local instance] Classical.propDecidable

noncomputable section

private theorem one_sub_mul_one_sub_ge {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    1 - (x + y) ≤ (1 - x) * (1 - y) := by
  nlinarith only [mul_nonneg hx hy]

private theorem comap_multipartite {α β : Type*} {G : SimpleGraph β} {s : ℕ}
    (e : α ≃ β) (h : Multipartite G s) : Multipartite (G.comap e) s := by
  obtain ⟨col, hcol⟩ := h
  exact ⟨col ∘ e, fun u v huv => hcol (e u) (e v) huv⟩

private theorem comap_mis_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {G : SimpleGraph β} (e : α ≃ β) (S : Finset α) :
    MIS (G.comap e) S ↔ MIS G (S.map e.toEmbedding) := by
  constructor
  · rintro ⟨hI, hM⟩
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hb
      exact hI u hu v hv hab
    · intro b hb
      have hu : e.symm b ∉ S := fun h =>
        hb (Finset.mem_map.mpr ⟨e.symm b, h, by simp⟩)
      obtain ⟨v, hv, hvb⟩ := hM (e.symm b) hu
      refine ⟨e v, Finset.mem_map.mpr ⟨v, hv, rfl⟩, ?_⟩
      simpa using hvb
  · rintro ⟨hI, hM⟩
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv
      exact hI (e u) (Finset.mem_map_of_mem _ hu) (e v) (Finset.mem_map_of_mem _ hv) huv
    · intro u hu
      have heu : e u ∉ S.map e.toEmbedding := fun h => by
        obtain ⟨v, hv, hve⟩ := Finset.mem_map.mp h
        exact hu (e.injective hve ▸ hv)
      obtain ⟨b, hb, hbu⟩ := hM (e u) heu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hb
      exact ⟨v, hv, hbu⟩

private theorem comap_misLower {α β : Type*} {G : SimpleGraph β} {r : ℝ}
    (e : α ≃ β) (h : MISLower G r) : MISLower (G.comap e) r := by
  intro S hS
  have hm : MIS G (S.map e.toEmbedding) := (comap_mis_iff e S).mp hS
  simpa [Finset.card_map] using h _ hm

private theorem comap_tauLower {α β : Type*} {G : SimpleGraph β} {r : ℝ}
    (e : α ≃ β) (h : TauLower G r) : TauLower (G.comap e) r := by
  intro T hT
  have hT' : Hits G (T.map e.toEmbedding) := by
    intro S hS
    have hpre : MIS (G.comap e) (S.map e.symm.toEmbedding) := by
      rw [comap_mis_iff]
      convert hS using 1
      ext b; simp
    obtain ⟨u, hu, huT⟩ := hT _ hpre
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hu
    exact ⟨b, hb, Finset.mem_map.mpr ⟨e.symm b, huT, by simp⟩⟩
  simpa [Finset.card_map] using h _ hT'

private theorem mis_factor_ge {b ℓ M a r lc n : ℕ} {X c : ℝ}
    (hb : 1000 ≤ b) (hℓ_ge : 2 ≤ ℓ) (hℓ_sq : ℓ ^ 2 ≤ b)
    (hc : 0 < c) (hc_bound : c ≤ 1 - 100 / (ℓ : ℝ))
    (hM_pos : 0 < M) (hX_pos : 0 < X)
    (hX_eq : X = (1 - 1 / (b : ℝ)) * (n : ℝ) / ((b : ℝ) * (M : ℝ)))
    (hr_eq : r = a / ℓ)
    (ha_frac : (1 - 4 / (b : ℝ)) * (M : ℝ) ≤ (a : ℝ))
    (ha_large : 16 * b * ℓ ^ 3 ≤ a)
    (hblc : (1 - 1 / (b : ℝ) ^ 10) * (b : ℝ) * X ≤ ((b * lc : ℕ) : ℝ)) :
    c * (n : ℝ) ≤
      ((r : ℝ) - (r : ℝ) / (ℓ : ℝ)) * ((ℓ : ℝ) - 1) *
        (1 - (16 + (ℓ : ℝ)) / (b : ℝ)) * ((b : ℝ) * (lc : ℝ)) := by
  have hbR : (1000 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith only [hbR]
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by linarith only [hbR]
  have hℓR : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_ge
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by linarith only [hℓR]
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hℓ_sqR : (ℓ : ℝ) ^ 2 ≤ (b : ℝ) := by exact_mod_cast hℓ_sq
  have hℓ_le_b : (ℓ : ℝ) ≤ (b : ℝ) := by nlinarith only [hℓR, hℓ_sqR]
  have hinv_b : 1 / (b : ℝ) ≤ 1 / (ℓ : ℝ) :=
    one_div_le_one_div_of_le hℓ_pos hℓ_le_b
  have hinv_b10 : 1 / (b : ℝ) ^ 10 ≤ 1 / (ℓ : ℝ) :=
    (one_div_le_one_div_of_le hb_pos (by
      simpa using pow_le_pow_right₀ hb1 (show 1 ≤ 10 by norm_num))).trans hinv_b
  have hℓ_div_b : (ℓ : ℝ) / (b : ℝ) ≤ 1 / (ℓ : ℝ) := by
    rw [div_le_div_iff₀ hb_pos hℓ_pos, one_mul, ← sq]; exact hℓ_sqR
  have hinv_ℓ : 1 / (ℓ : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hℓR
  -- `r * ℓ ≥ (1 - 1 / ℓ) * a`
  have ha_mod : a < r * ℓ + ℓ := by
    rw [hr_eq, mul_comm]; exact Nat.lt_mul_div_succ a (by omega)
  have hℓ2_le_a : ℓ ^ 2 ≤ a := by
    have : 1 ≤ 16 * b * ℓ := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc ℓ ^ 2 = 1 * ℓ ^ 2 := (one_mul _).symm
      _ ≤ (16 * b * ℓ) * ℓ ^ 2 := Nat.mul_le_mul_right _ this
      _ = 16 * b * ℓ ^ 3 := by ring
      _ ≤ a := ha_large
  have hℓ2_le_aR : (ℓ : ℝ) ^ 2 ≤ (a : ℝ) := by exact_mod_cast hℓ2_le_a
  have hrℓ_ge : (1 - 1 / (ℓ : ℝ)) * (a : ℝ) ≤ (r : ℝ) * (ℓ : ℝ) := by
    have h1 : (a : ℝ) - (ℓ : ℝ) ≤ (r : ℝ) * (ℓ : ℝ) := by
      have : (a : ℝ) ≤ (r : ℝ) * (ℓ : ℝ) + (ℓ : ℝ) := by exact_mod_cast ha_mod.le
      linarith only [this]
    have h2 : (ℓ : ℝ) ≤ (a : ℝ) / (ℓ : ℝ) := by
      rw [le_div_iff₀ hℓ_pos, ← sq]; exact hℓ2_le_aR
    linarith only [h1, h2, show (1 - 1 / (ℓ : ℝ)) * (a : ℝ) = (a : ℝ) - (a : ℝ) / (ℓ : ℝ) by ring]
  -- `(r - r / ℓ) * (ℓ - 1) = (r * ℓ) * (1 - 1 / ℓ)^2 ≥ (1 - 3 / ℓ) * a`
  have hf1_eq : ((r : ℝ) - (r : ℝ) / (ℓ : ℝ)) * ((ℓ : ℝ) - 1) =
      (r : ℝ) * (ℓ : ℝ) * (1 - 1 / (ℓ : ℝ)) ^ 2 := by
    field_simp
  have h3ℓ : 1 - 3 / (ℓ : ℝ) ≤ (1 - 1 / (ℓ : ℝ)) * (1 - 1 / (ℓ : ℝ)) ^ 2 := by
    have h1 := one_sub_mul_one_sub_ge (x := 1 / (ℓ : ℝ)) (y := 1 / (ℓ : ℝ))
      (by positivity) (by positivity)
    have h2 : 1 - 2 / (ℓ : ℝ) ≤ (1 - 1 / (ℓ : ℝ)) ^ 2 := by
      rw [sq]; linarith only [h1, show 1 / (ℓ : ℝ) + 1 / (ℓ : ℝ) = 2 / (ℓ : ℝ) by ring]
    have h3 := one_sub_mul_one_sub_ge (x := 1 / (ℓ : ℝ)) (y := 2 / (ℓ : ℝ))
      (by positivity) (by positivity)
    have h4 : (1 - 1 / (ℓ : ℝ)) * (1 - 2 / (ℓ : ℝ)) ≤
        (1 - 1 / (ℓ : ℝ)) * (1 - 1 / (ℓ : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (by linarith only [hinv_ℓ])
    linarith only [h3, h4, show 1 / (ℓ : ℝ) + 2 / (ℓ : ℝ) = 3 / (ℓ : ℝ) by ring]
  have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have h16_nn : 0 ≤ 1 - (16 + (ℓ : ℝ)) / (b : ℝ) := by
    rw [sub_nonneg, div_le_one hb_pos]
    have h16 : (16 : ℝ) ≤ (b : ℝ) / 2 := by linarith only [hbR]
    have hℓ_half : (ℓ : ℝ) ≤ (b : ℝ) / 2 := by nlinarith only [hℓR, hℓ_sqR]
    linarith only [h16, hℓ_half]
  have h3ℓ_nn : 0 ≤ 1 - 100 / (ℓ : ℝ) := by linarith only [hc, hc_bound]
  -- Combine directly using explicit nonnegativity of `1 - 3/ℓ`, `1 - 4/b`, etc.
  have h_a_bound : (1 - 3 / (ℓ : ℝ)) * (1 - 4 / (b : ℝ)) * (M : ℝ) ≤
      ((r : ℝ) - (r : ℝ) / (ℓ : ℝ)) * ((ℓ : ℝ) - 1) := by
    rw [hf1_eq]
    have hsub : (1 - 3 / (ℓ : ℝ)) * (a : ℝ) ≤ (r : ℝ) * (ℓ : ℝ) * (1 - 1 / (ℓ : ℝ)) ^ 2 := by
      calc (1 - 3 / (ℓ : ℝ)) * (a : ℝ)
          ≤ ((1 - 1 / (ℓ : ℝ)) * (1 - 1 / (ℓ : ℝ)) ^ 2) * (a : ℝ) :=
            mul_le_mul_of_nonneg_right h3ℓ ha_nn
        _ = (1 - 1 / (ℓ : ℝ)) * (a : ℝ) * (1 - 1 / (ℓ : ℝ)) ^ 2 := by ring
        _ ≤ (r : ℝ) * (ℓ : ℝ) * (1 - 1 / (ℓ : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right hrℓ_ge (sq_nonneg _)
    have h3_le : 1 - 100 / (ℓ : ℝ) ≤ 1 - 3 / (ℓ : ℝ) := by
      have : 3 / (ℓ : ℝ) ≤ 100 / (ℓ : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) hℓ_pos.le
      linarith only [this]
    calc (1 - 3 / (ℓ : ℝ)) * (1 - 4 / (b : ℝ)) * (M : ℝ)
        = (1 - 3 / (ℓ : ℝ)) * ((1 - 4 / (b : ℝ)) * (M : ℝ)) := by ring
      _ ≤ (1 - 3 / (ℓ : ℝ)) * (a : ℝ) :=
          mul_le_mul_of_nonneg_left ha_frac (by linarith only [h3ℓ_nn, h3_le])
      _ ≤ (r : ℝ) * (ℓ : ℝ) * (1 - 1 / (ℓ : ℝ)) ^ 2 := hsub
  have hbMX : (b : ℝ) * (M : ℝ) * X = (1 - 1 / (b : ℝ)) * (n : ℝ) := by
    rw [hX_eq]; field_simp
  have h4b_nn : 0 ≤ 1 - 4 / (b : ℝ) := by
    rw [sub_nonneg, div_le_one hb_pos]; linarith only [hbR]
  have hb10_nn : 0 ≤ 1 - 1 / (b : ℝ) ^ 10 := by
    rw [sub_nonneg, div_le_one (by positivity)]; exact one_le_pow₀ hb1
  have h1b_nn : 0 ≤ 1 - 1 / (b : ℝ) := by
    rw [sub_nonneg, div_le_one hb_pos]; exact hb1
  have hblc' : (1 - 1 / (b : ℝ) ^ 10) * (b : ℝ) * X ≤ (b : ℝ) * (lc : ℝ) := by
    simpa [Nat.cast_mul] using hblc
  have h3_nn : 0 ≤ 1 - 3 / (ℓ : ℝ) := by
    have : 3 / (ℓ : ℝ) ≤ 100 / (ℓ : ℝ) := div_le_div_of_nonneg_right (by norm_num) hℓ_pos.le
    linarith only [h3ℓ_nn, this]
  have hprod_ge : c ≤ (1 - 3 / (ℓ : ℝ)) * (1 - 4 / (b : ℝ)) *
      (1 - (16 + (ℓ : ℝ)) / (b : ℝ)) * (1 - 1 / (b : ℝ) ^ 10) * (1 - 1 / (b : ℝ)) := by
    have p1 := one_sub_mul_one_sub_ge (x := 3 / (ℓ : ℝ)) (y := 4 / (b : ℝ))
      (by positivity) (by positivity)
    have p2 := (one_sub_mul_one_sub_ge (x := 3 / (ℓ : ℝ) + 4 / (b : ℝ))
        (y := (16 + (ℓ : ℝ)) / (b : ℝ)) (by positivity) (by positivity)).trans
      (mul_le_mul_of_nonneg_right p1 h16_nn)
    have p3 := (one_sub_mul_one_sub_ge
        (x := 3 / (ℓ : ℝ) + 4 / (b : ℝ) + (16 + (ℓ : ℝ)) / (b : ℝ))
        (y := 1 / (b : ℝ) ^ 10) (by positivity) (by positivity)).trans
      (mul_le_mul_of_nonneg_right p2 hb10_nn)
    have p4 := (one_sub_mul_one_sub_ge
        (x := 3 / (ℓ : ℝ) + 4 / (b : ℝ) + (16 + (ℓ : ℝ)) / (b : ℝ) + 1 / (b : ℝ) ^ 10)
        (y := 1 / (b : ℝ)) (by positivity) (by positivity)).trans
      (mul_le_mul_of_nonneg_right p3 h1b_nn)
    have hsum : 3 / (ℓ : ℝ) + 4 / (b : ℝ) + (16 + (ℓ : ℝ)) / (b : ℝ) +
        1 / (b : ℝ) ^ 10 + 1 / (b : ℝ) ≤ 100 / (ℓ : ℝ) := by
      have heq : (16 + (ℓ : ℝ)) / (b : ℝ) = 16 / (b : ℝ) + (ℓ : ℝ) / (b : ℝ) := add_div _ _ _
      rw [heq]
      linarith only [hinv_b, hinv_b10, hℓ_div_b, hℓ_pos,
        show 4 / (b : ℝ) = 4 * (1 / (b : ℝ)) by ring,
        show 16 / (b : ℝ) = 16 * (1 / (b : ℝ)) by ring,
        show 3 / (ℓ : ℝ) = 3 * (1 / (ℓ : ℝ)) by ring,
        show 100 / (ℓ : ℝ) = 100 * (1 / (ℓ : ℝ)) by ring,
        show (0 : ℝ) ≤ 1 / (ℓ : ℝ) by positivity]
    linarith only [hc_bound, hsum, p4]
  have h1 : (1 - 3 / (ℓ : ℝ)) * (1 - 4 / (b : ℝ)) * (M : ℝ) *
        (1 - (16 + (ℓ : ℝ)) / (b : ℝ)) ≤
      ((r : ℝ) - (r : ℝ) / (ℓ : ℝ)) * ((ℓ : ℝ) - 1) * (1 - (16 + (ℓ : ℝ)) / (b : ℝ)) :=
    mul_le_mul_of_nonneg_right h_a_bound h16_nn
  have h2 : (1 - 3 / (ℓ : ℝ)) * (1 - 4 / (b : ℝ)) * (1 - (16 + (ℓ : ℝ)) / (b : ℝ)) *
        (1 - 1 / (b : ℝ) ^ 10) * ((b : ℝ) * (M : ℝ) * X) ≤
      ((r : ℝ) - (r : ℝ) / (ℓ : ℝ)) * ((ℓ : ℝ) - 1) *
        (1 - (16 + (ℓ : ℝ)) / (b : ℝ)) * ((b : ℝ) * (lc : ℝ)) := by
    have hlhs : (1 - 3 / (ℓ : ℝ)) * (1 - 4 / (b : ℝ)) * (1 - (16 + (ℓ : ℝ)) / (b : ℝ)) *
          (1 - 1 / (b : ℝ) ^ 10) * ((b : ℝ) * (M : ℝ) * X) =
        ((1 - 3 / (ℓ : ℝ)) * (1 - 4 / (b : ℝ)) * (M : ℝ) * (1 - (16 + (ℓ : ℝ)) / (b : ℝ))) *
          ((1 - 1 / (b : ℝ) ^ 10) * (b : ℝ) * X) := by ring
    rw [hlhs]
    exact mul_le_mul h1 hblc' (mul_nonneg (mul_nonneg hb10_nn hb_pos.le) hX_pos.le)
      ((mul_nonneg (mul_nonneg (mul_nonneg h3_nn h4b_nn) hMR.le) h16_nn).trans h1)
  rw [hbMX] at h2
  calc c * (n : ℝ)
      ≤ ((1 - 3 / (ℓ : ℝ)) * (1 - 4 / (b : ℝ)) * (1 - (16 + (ℓ : ℝ)) / (b : ℝ)) *
          (1 - 1 / (b : ℝ) ^ 10) * (1 - 1 / (b : ℝ))) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hprod_ge (Nat.cast_nonneg n)
    _ = (1 - 3 / (ℓ : ℝ)) * (1 - 4 / (b : ℝ)) * (1 - (16 + (ℓ : ℝ)) / (b : ℝ)) *
          (1 - 1 / (b : ℝ) ^ 10) * ((1 - 1 / (b : ℝ)) * (n : ℝ)) := by ring
    _ ≤ _ := h2

/-- **O04 (Main Part I linear-transversal construction at all densities `c ∈ (0, 1)`):**
    For every `0 < c < 1`, there exist `δ > 0` and `s > 0` such that for all sufficiently large
    `n`, there is an `s`-partite graph on `Fin n` with every maximal independent set of size at
    least `c * n` and every MIS-transversal of size at least `δ * n`. -/
theorem O04_linear_all_c :
    ∀ c : ℝ, 0 < c → c < 1 →
      ∃ (δ : ℝ) (s : ℕ), 0 < δ ∧ 0 < s ∧
        ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
          Multipartite G s ∧ MISLower G (c * (n : ℝ)) ∧ TauLower G (δ * (n : ℝ)) := by
  intro c hc hc1
  let B₀ : ℕ := max 1000 ((⌈100 / (1 - c)⌉₊ + 1) ^ 2)
  have hO01 := (O01_outer_grid_of_I04 I04_inner_pin).and (eventually_ge_atTop B₀)
  obtain ⟨b, ⟨hb1000, ξ, hξ_pos, _, hEv_n⟩, hbB₀⟩ := Filter.Eventually.exists hO01
  have hbR : (1000 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1000
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith only [hbR]
  have h1b_pos : 0 < 1 - 1 / (b : ℝ) := by
    have : 1 / (b : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hbR])
    linarith only [this]
  let δ : ℝ := min (ξ * (1 - 1 / (b : ℝ)) / (b : ℝ)) ((1 - 1 / (b : ℝ)) / (8 * (b : ℝ) ^ 4))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hℓb_ge : ⌈100 / (1 - c)⌉₊ + 1 ≤ Nat.sqrt b :=
    Nat.le_sqrt'.mpr ((le_max_right _ _).trans hbB₀)
  have hℓb_pos : (0 : ℝ) < (Nat.sqrt b : ℝ) := by exact_mod_cast (by omega : 0 < Nat.sqrt b)
  have hc_bound : c ≤ 1 - 100 / (Nat.sqrt b : ℝ) := by
    have h1 : 100 / (1 - c) ≤ (Nat.sqrt b : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈100 / (1 - c)⌉₊ ≤ Nat.sqrt b))
    have h2 : 100 ≤ (Nat.sqrt b : ℝ) * (1 - c) := (div_le_iff₀ (by linarith only [hc1])).mp h1
    have h3 : 100 / (Nat.sqrt b : ℝ) ≤ 1 - c := (div_le_iff₀ hℓb_pos).mpr (by linarith only [h2])
    linarith only [h3]
  refine ⟨δ, b + 1, hδ_pos, Nat.succ_pos b, ?_⟩
  filter_upwards [hEv_n] with n ⟨sc, lc, gc, H, π, hHV, hblc_lo, _, _, hHcov, hV_card, hπ⟩
  have : NeZero sc.ℓ := ⟨by have := sc.hℓ_ge; omega⟩
  obtain ⟨grp⟩ := exists_blockGrouping sc.g sc.r sc.ℓ sc.hr_mul_le
  let G_grid := sc.g.fullGraph H π
  let G_out := outerGraph G_grid grp sc.d0 (q := sc.q)
  let N_out : ℕ := Fintype.card (OuterVertex sc.g lc gc sc.r sc.ℓ sc.q)
  have hM_pos : 0 < sc.g.M := sc.g.M_pos
  have hMR : (0 : ℝ) < (sc.g.M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hℓ_pos : (0 : ℝ) < (sc.ℓ : ℝ) := Nat.cast_pos.mpr (by have := sc.hℓ_ge; omega)
  have hℓ_sqR : (sc.ℓ : ℝ) ^ 2 ≤ (b : ℝ) := by exact_mod_cast sc.hℓ_sq
  have hℓ_le_b : (sc.ℓ : ℝ) ≤ (b : ℝ) := by
    have : (2 : ℝ) ≤ (sc.ℓ : ℝ) := by exact_mod_cast sc.hℓ_ge
    nlinarith only [this, hℓ_sqR]
  have hbMX : (b : ℝ) * (sc.g.M : ℝ) * sc.X = (1 - 1 / (b : ℝ)) * (n : ℝ) := by
    rw [sc.hX_eq]; field_simp
  have hMX : (sc.g.M : ℝ) * sc.X = (1 - 1 / (b : ℝ)) * (n : ℝ) / (b : ℝ) := by
    rw [sc.hX_eq]; field_simp
  -- 1. `0 < N_out ≤ n`
  have hN_card_eq : N_out = Fintype.card (sc.g.GridVertex lc gc) +
      sc.g.b * sc.ℓ * sc.g.t * sc.ℓ ^ sc.r * sc.q := by
    simp only [N_out, Fintype.card_sum, Fintype.card_prod, card_wordName,
      Fintype.card_fin]
    ring
  have hN_pos : 0 < N_out := by
    rw [hN_card_eq, sc.hb_eq]
    have h1 : 0 < b * sc.ℓ * sc.g.t * sc.ℓ ^ sc.r * sc.q := by
      have := sc.ht_pos; have := sc.hℓ_ge; have := sc.hq_pos; positivity
    omega
  have hN_le : N_out ≤ n := by
    suffices h : (N_out : ℝ) ≤ (n : ℝ) by exact_mod_cast h
    rw [hN_card_eq, sc.hb_eq]; push_cast
    have hwords : (b : ℝ) * (sc.ℓ : ℝ) * (sc.g.t : ℝ) * (sc.ℓ : ℝ) ^ sc.r * (sc.q : ℝ) ≤
        (sc.g.M : ℝ) * sc.X / (b : ℝ) := by
      rw [le_div_iff₀ hb_pos]
      simpa [show (b : ℝ) * (sc.ℓ : ℝ) * (sc.g.t : ℝ) * (sc.ℓ : ℝ) ^ sc.r * (sc.q : ℝ) * (b : ℝ) =
        (b : ℝ) ^ 2 * (sc.ℓ : ℝ) * (sc.g.t : ℝ) * (sc.ℓ : ℝ) ^ sc.r * (sc.q : ℝ) by ring]
        using sc.hq_upper
    have hsum : (Fintype.card (sc.g.GridVertex lc gc) : ℝ) +
          (b : ℝ) * (sc.ℓ : ℝ) * (sc.g.t : ℝ) * (sc.ℓ : ℝ) ^ sc.r * (sc.q : ℝ) ≤
        (1 + 67 / (b : ℝ) ^ 2) * (1 - 1 / (b : ℝ)) * (n : ℝ) := by
      calc _ ≤ (1 + 66 / (b : ℝ) ^ 2) * (b : ℝ) * (sc.g.M : ℝ) * sc.X +
              (sc.g.M : ℝ) * sc.X / (b : ℝ) := add_le_add hV_card hwords
        _ = (1 + 67 / (b : ℝ) ^ 2) * ((b : ℝ) * (sc.g.M : ℝ) * sc.X) := by field_simp; ring
        _ = (1 + 67 / (b : ℝ) ^ 2) * (1 - 1 / (b : ℝ)) * (n : ℝ) := by rw [hbMX]; ring
    have hfac : (1 + 67 / (b : ℝ) ^ 2) * (1 - 1 / (b : ℝ)) ≤ 1 := by
      have hdiff : 1 - (1 + 67 / (b : ℝ) ^ 2) * (1 - 1 / (b : ℝ)) =
          ((b : ℝ) * ((b : ℝ) - 67) + 67) / (b : ℝ) ^ 3 := by field_simp; ring
      have hnn : 0 ≤ ((b : ℝ) * ((b : ℝ) - 67) + 67) / (b : ℝ) ^ 3 :=
        div_nonneg (by nlinarith only [hbR]) (by positivity)
      linarith only [hdiff, hnn]
    nlinarith only [hsum, hfac, Nat.cast_nonneg (α := ℝ) n]
  -- 2. Multipartite
  have hleaf_ind : ∀ x₁ c₁ i₁ x₂ c₂ i₂, ¬ G_grid.Adj (.leaf x₁ c₁ i₁) (.leaf x₂ c₂ i₂) :=
    fun x₁ c₁ i₁ x₂ c₂ i₂ => sc.g.fullGraph_leaves_indep hHV π x₁ x₂ c₁ c₂ i₁ i₂
  have hguard_ind : ∀ c y₁ k₁ i₁ y₂ k₂ i₂, ¬ G_grid.Adj (.guard c y₁ k₁ i₁) (.guard c y₂ k₂ i₂) :=
    fun c y₁ k₁ i₁ y₂ k₂ i₂ => sc.g.fullGraph_guard_color_indep hHV π c y₁ y₂ k₁ k₂ i₁ i₂
  have hMP_out : Multipartite G_out (b + 1) := by
    obtain ⟨col, hcol⟩ := outerGraph_multipartite G_grid grp sc.d0 (q := sc.q) hleaf_ind hguard_ind
    exact ⟨fun v => (col v).cast (congrArg Nat.succ sc.hb_eq),
      fun u v huv heq => hcol u v huv (Fin.ext (by simpa using congrArg Fin.val heq))⟩
  -- 3. MISLower `c * n`
  have hMIS_raw := O02_mis_lower G_grid grp sc.d0 (q := sc.q) sc.hℓ_ge
    (by
      rw [sc.hb_eq]
      have : (sc.ℓ : ℝ) ≤ (b : ℝ) / 2 := by
        have h2 : (2 : ℝ) ≤ (sc.ℓ : ℝ) := by exact_mod_cast sc.hℓ_ge
        nlinarith only [h2, hℓ_sqR]
      exact_mod_cast (by linarith only [this, hbR] : 16 + (sc.ℓ : ℝ) ≤ (b : ℝ)))
    sc.hd0_mul_le (sc.hr_mul_le.trans sc.ha_le_M)
    hleaf_ind
    (by
      intro I hI hInl x
      have hIg : ∀ u ∈ I, ¬ u.isLeaf := by
        intro u hu hl
        cases u with
        | leaf x' c' i' => exact hInl _ hu x' c' i' rfl
        | guard _ _ _ _ => exact hl
      have heq : (Finset.univ.filter fun ci : Fin sc.g.b × Fin lc =>
          ∃ u ∈ I, G_grid.Adj u (.leaf x ci.1 ci.2)) =
          sc.g.dominatedLeavesAt H π I x := by
        ext ci
        simp only [GridParams.dominatedLeavesAt, Finset.mem_filter, Finset.mem_univ, true_and,
          G_grid]
        exact exists_congr fun u => and_congr_right fun _ => SimpleGraph.adj_comm _ _ _
      rw [heq]
      refine (sc.g.guard_leaf_coverage hHV hHcov π hI hIg x).trans ?_
      rw [max_eq_right]
      linarith only [Nat.cast_nonneg (α := ℝ) lc])
  have hMIS_out : MISLower G_out (c * (n : ℝ)) := by
    have hfb := mis_factor_ge hb1000 sc.hℓ_ge sc.hℓ_sq hc
      (by rwa [sc.hℓ_eq] : c ≤ 1 - 100 / (sc.ℓ : ℝ))
      hM_pos sc.hX_pos sc.hX_eq sc.hr_eq
      (by simpa [sc.hb_eq] using sc.ha_ge_frac) sc.ha_large hblc_lo
    rw [sc.hb_eq] at hMIS_raw
    exact fun S hS => hfb.trans (hMIS_raw S hS)
  -- 4. TauLower `δ * n`
  have hTau_out : TauLower G_out (δ * (n : ℝ)) := by
    intro P hP
    by_contra hlt
    push Not at hlt
    let T : Finset (sc.g.GridVertex lc gc) := Finset.univ.filter fun v => Sum.inl v ∈ P
    have hT_card : T.card ≤ P.card := by
      have himg : T.image (Sum.inl : sc.g.GridVertex lc gc → OuterVertex sc.g lc gc sc.r sc.ℓ sc.q) ⊆ P := by
        intro u hu
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
        exact (Finset.mem_filter.mp hv).2
      rw [← Finset.card_image_of_injective T (Sum.inl_injective (β := WordName sc.g.t sc.r sc.ℓ sc.q × Fin sc.g.b))]
      exact Finset.card_le_card himg
    have hT_le : (T.card : ℝ) ≤ ξ * (sc.g.M : ℝ) * sc.X := by
      have hδ1 : δ ≤ ξ * (1 - 1 / (b : ℝ)) / (b : ℝ) := min_le_left _ _
      have h1 : (T.card : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hT_card
      have h2 : δ * (n : ℝ) ≤ ξ * (1 - 1 / (b : ℝ)) / (b : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hδ1 (Nat.cast_nonneg n)
      have h3 : ξ * (1 - 1 / (b : ℝ)) / (b : ℝ) * (n : ℝ) = ξ * (sc.g.M : ℝ) * sc.X := by
        rw [mul_assoc ξ, hMX]; ring
      linarith only [h1, hlt, h2, h3]
    let GoodP : Finset (Fin sc.g.t) := Finset.univ.filter fun p : Fin sc.g.t =>
      (((sc.g.blocks p).filter fun x => gridBlockHit H p x (π p x) T).card : ℝ) ≤
        (sc.g.numBlocks : ℝ) / (4 * (sc.ℓ : ℝ) ^ 3)
    have hGood_card : (sc.g.t : ℝ) / 2 ≤ (GoodP.card : ℝ) := hπ T hT_le
    have hgood : ∀ p ∈ GoodP,
        (Finset.univ.filter fun i : Fin sc.r =>
          ∃ α : ZMod sc.ℓ, blockHit H π P p (grp.pt p i α)).card ≤ sc.d0 := by
      intro p hp
      let S_bad := Finset.univ.filter fun i : Fin sc.r =>
        ∃ α : ZMod sc.ℓ, blockHit H π P p (grp.pt p i α)
      have hpick : ∀ i : {i : Fin sc.r // i ∈ S_bad},
          ∃ α : ZMod sc.ℓ, blockHit H π P p (grp.pt p i.1 α) :=
        fun i => (Finset.mem_filter.mp i.2).2
      choose αf hαf using hpick
      let f : {i : Fin sc.r // i ∈ S_bad} → sc.g.Pt := fun i => grp.pt p i.1 (αf i)
      have hf_inj : Function.Injective f := fun i₁ i₂ heq =>
        Subtype.ext (grp.inj p i₁.1 (αf i₁) i₂.1 (αf i₂) heq).1
      have hf_sub : S_bad.attach.image f ⊆
          (sc.g.blocks p).filter fun x => gridBlockHit H p x (π p x) T := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          grp.isBlock p i.1 (αf i)⟩, ?_⟩
        intro M hM
        obtain ⟨w, hwM, hwP⟩ := hαf i M hM
        exact ⟨w, hwM, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwP⟩⟩⟩
      have hle_nat : S_bad.card ≤
          ((sc.g.blocks p).filter fun x => gridBlockHit H p x (π p x) T).card := by
        calc S_bad.card = S_bad.attach.card := Finset.card_attach.symm
          _ = (S_bad.attach.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
          _ ≤ _ := Finset.card_le_card hf_sub
      have hle_r : (S_bad.card : ℝ) ≤ (sc.d0 : ℝ) :=
        (by exact_mod_cast hle_nat : (S_bad.card : ℝ) ≤ _).trans
          ((Finset.mem_filter.mp hp).2.trans sc.hd0_ge_hit)
      exact_mod_cast hle_r
    have hP_lt_nat : P.card < GoodP.card * sc.ℓ ^ sc.r * sc.q := by
      suffices h : (P.card : ℝ) < (GoodP.card : ℝ) * (sc.ℓ : ℝ) ^ sc.r * (sc.q : ℝ) by
        exact_mod_cast h
      have hδ2 : δ ≤ (1 - 1 / (b : ℝ)) / (8 * (b : ℝ) ^ 4) := min_le_right _ _
      have hstep1 : δ * (n : ℝ) ≤ (sc.g.M : ℝ) * sc.X / (8 * (b : ℝ) ^ 3) := by
        calc δ * (n : ℝ) ≤ (1 - 1 / (b : ℝ)) / (8 * (b : ℝ) ^ 4) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right hδ2 (Nat.cast_nonneg n)
          _ = (sc.g.M : ℝ) * sc.X / (8 * (b : ℝ) ^ 3) := by rw [hMX]; field_simp
      have hstep2 : (sc.g.M : ℝ) * sc.X / (8 * (b : ℝ) ^ 3) ≤
          (sc.g.M : ℝ) * sc.X / (4 * (b : ℝ) ^ 2 * (sc.ℓ : ℝ)) := by
        apply div_le_div_of_nonneg_left (mul_nonneg hMR.le sc.hX_pos.le) (by positivity)
        nlinarith only [hℓ_le_b, hℓ_pos, show (0 : ℝ) < (b : ℝ) ^ 2 by positivity,
          show (b : ℝ) ^ 3 = (b : ℝ) ^ 2 * (b : ℝ) by ring]
      have hstep3 : (sc.g.M : ℝ) * sc.X / (4 * (b : ℝ) ^ 2 * (sc.ℓ : ℝ)) ≤
          ((sc.g.t : ℝ) / 2) * (sc.ℓ : ℝ) ^ sc.r * (sc.q : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [sc.hq_lower,
          show (sc.g.t : ℝ) / 2 * (sc.ℓ : ℝ) ^ sc.r * (sc.q : ℝ) *
            (4 * (b : ℝ) ^ 2 * (sc.ℓ : ℝ)) =
            4 * ((b : ℝ) ^ 2 * (sc.ℓ : ℝ) * (sc.g.t : ℝ) * (sc.ℓ : ℝ) ^ sc.r * (sc.q : ℝ) / 2)
            by ring]
      have hstep4 : ((sc.g.t : ℝ) / 2) * (sc.ℓ : ℝ) ^ sc.r * (sc.q : ℝ) ≤
          (GoodP.card : ℝ) * (sc.ℓ : ℝ) ^ sc.r * (sc.q : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGood_card (by positivity))
          (by positivity)
      linarith only [hlt, hstep1, hstep2, hstep3, hstep4]
    obtain ⟨S, hS_mis, hS_disj⟩ := O03_exists_avoiding_mis H π G_grid
      (fun hx₁ hx₂ w₁ w₂ => sc.g.second_separation hHV π hx₁ hx₂ w₁ w₂)
      grp sc.d0 P GoodP hgood hP_lt_nat
    obtain ⟨v, hvS, hvP⟩ := hP S hS_mis
    exact Finset.disjoint_left.mp hS_disj hvS hvP
  -- 5. Transport to `Fin N_out` and pad to `Fin n` via `B03_pad_to_larger`
  let e : Fin N_out ≃ OuterVertex sc.g lc gc sc.r sc.ℓ sc.q := (Fintype.equivFin _).symm
  let G₁ : SimpleGraph (Fin N_out) := G_out.comap e
  obtain ⟨G, hG_mis, hG_tau, _, hG_mp⟩ := B03_pad_to_larger G₁ hN_pos hN_le
  exact ⟨G, hG_mp _ (comap_multipartite e hMP_out),
    hG_mis _ (comap_misLower e hMIS_out),
    (hG_tau _).mp (comap_tauLower e hTau_out)⟩

end

end JSP496
