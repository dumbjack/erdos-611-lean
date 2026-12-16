module

public import JSP496.Basic
public import JSP496.Targets
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace JSP496

open Filter
open scoped Asymptotics

theorem indep_iff_compl_clique {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    Indep G S ↔ Gᶜ.IsClique (S : Set V) := by
  rw [SimpleGraph.isClique_compl, SimpleGraph.isIndepSet_iff]
  constructor
  · intro h a ha b hb _
    exact h a ha b hb
  · intro h a ha b hb
    by_cases hab : a = b
    · subst hab
      exact G.loopless.irrefl a
    · exact h ha hb hab

theorem mis_iff_maximal_compl_clique {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    MIS G S ↔ Maximal (fun T : Finset V => Gᶜ.IsClique (T : Set V)) S := by
  rw [B01_mis_iff_maximal]
  constructor
  · rintro ⟨hI, hM⟩
    refine ⟨(indep_iff_compl_clique G S).mp hI, ?_⟩
    intro T hT hST
    exact (hM T ((indep_iff_compl_clique G T).mpr hT) hST).le
  · intro h
    refine ⟨(indep_iff_compl_clique G S).mpr h.1, ?_⟩
    intro T hT hST
    exact le_antisymm (h.2 ((indep_iff_compl_clique G T).mp hT) hST) hST

theorem misLower_iff_allMaximalCliques {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℝ) :
    MISLower G r ↔ AllMaximalCliquesAtLeast Gᶜ r := by
  constructor
  · intro h k hk
    obtain ⟨S, hS, rfl⟩ := hk
    exact h S ((mis_iff_maximal_compl_clique G S).mpr hS)
  · intro h S hS
    exact h S.card ⟨S, (mis_iff_maximal_compl_clique G S).mp hS, rfl⟩

theorem hits_iff_transversal {n : ℕ} (G : SimpleGraph (Fin n)) (h2 : MISLower G 2)
    (T : Finset (Fin n)) :
    Hits G T ↔ Gᶜ.IsCliqueTransversal T := by
  constructor
  · intro h S hS
    exact h S ((mis_iff_maximal_compl_clique G S).mpr hS.1)
  · intro h S hS
    have hcard : 2 ≤ S.card := by exact_mod_cast h2 S hS
    exact h S ⟨(mis_iff_maximal_compl_clique G S).mp hS, hcard⟩

theorem transversal_number_spec {n : ℕ} (G : SimpleGraph (Fin n)) :
    (∃ T : Finset (Fin n), G.IsCliqueTransversal T ∧ T.card = G.cliqueTransversalNumber) ∧
    ∀ T : Finset (Fin n), G.IsCliqueTransversal T → G.cliqueTransversalNumber ≤ T.card := by
  classical
  let K : Set ℕ := {k | ∃ T : Finset (Fin n), G.IsCliqueTransversal T ∧ T.card = k}
  have hAll : G.IsCliqueTransversal Finset.univ := by
    intro S hS
    have hh := hS.2
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact ⟨v, hv, Finset.mem_univ v⟩
  have hn : K.Nonempty := ⟨n, Finset.univ, hAll, by simp⟩
  change (∃ T : Finset (Fin n), G.IsCliqueTransversal T ∧ T.card = sInf K) ∧
    ∀ T : Finset (Fin n), G.IsCliqueTransversal T → sInf K ≤ T.card
  exact ⟨Nat.sInf_mem hn, fun T hT => Nat.sInf_le ⟨T, hT, rfl⟩⟩

theorem B02_complement_bridge {n : ℕ} (G : SimpleGraph (Fin n))
    (h2 : MISLower G 2) :
    (∀ r, MISLower G r ↔ AllMaximalCliquesAtLeast Gᶜ r) ∧
    (∀ r, TauLower G r ↔ r ≤ ((Gᶜ).cliqueTransversalNumber : ℝ)) ∧
    (∀ r, TauStrict G r ↔ r < ((Gᶜ).cliqueTransversalNumber : ℝ)) := by
  obtain ⟨⟨T, hT, hcard⟩, hMin⟩ := transversal_number_spec Gᶜ
  have hHit := (hits_iff_transversal G h2 T).mpr hT
  refine ⟨misLower_iff_allMaximalCliques G, ?_, ?_⟩
  · intro r
    constructor
    · intro h
      simpa [hcard] using h T hHit
    · intro h U hU
      have hc := hMin U ((hits_iff_transversal G h2 U).mp hU)
      exact h.trans (by exact_mod_cast hc)
  · intro r
    constructor
    · intro h
      simpa [hcard] using h T hHit
    · intro h U hU
      have hc := hMin U ((hits_iff_transversal G h2 U).mp hU)
      exact h.trans_le (by exact_mod_cast hc)

theorem R01_strong_of_O04
    (hO04 : ∀ c : ℝ, 0 < c → c < 1 →
      ∃ (δ : ℝ) (s : ℕ), 0 < δ ∧ 0 < s ∧
        ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
          Multipartite G s ∧ MISLower G (c * (n : ℝ)) ∧ TauLower G (δ * (n : ℝ))) :
    StrongPartITarget := by
  intro c hc hc1
  obtain ⟨δ, s, hδ, _, hEv⟩ := hO04 c hc hc1
  refine ⟨δ, hδ, ?_⟩
  have hN : ∀ᶠ n : ℕ in atTop, 2 ≤ c * (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (Nat.ceil (2 / c))] with n hn
    have h1 : 2 / c ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    exact (div_le_iff₀ hc).mp h1 |>.trans_eq (mul_comm _ _)
  filter_upwards [hEv, hN] with n hn h2n
  obtain ⟨G, _, hMIS, hTau⟩ := hn
  have h2 : MISLower G 2 := fun S hS => h2n.trans (hMIS S hS)
  obtain ⟨hB1, hB2, _⟩ := B02_complement_bridge G h2
  exact ⟨Gᶜ, (hB1 _).mp hMIS, (hB2 _).mp hTau⟩

theorem R01_neg_of_strong (h : StrongPartITarget) : PartIAnswer := by
  intro hi
  obtain ⟨δ, hδ, hEv⟩ := h (1 / 2) (by norm_num) (by norm_num)
  have hBound := hi (1 / 2) (by norm_num) (δ / 2) (by positivity)
  have hFalse : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hEv, hBound, eventually_ge_atTop (1 : ℕ)] with n hn hb hn1
    obtain ⟨G, hG, hτ⟩ := hn
    have hu := hb G hG
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    nlinarith
  exact (Filter.Eventually.exists hFalse).elim fun _ hn => hn

theorem exists_clique_size {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ k ∈ G.cliqueSizes, k ≤ n := by
  classical
  let F : Finset (Finset (Fin n)) := Finset.univ.filter fun T => G.IsClique (T : Set (Fin n))
  have hF : F.Nonempty := ⟨∅, by simp [F]⟩
  obtain ⟨S, hSF, hSmax⟩ := Finset.exists_maximal hF
  refine ⟨S.card, ⟨S, ?_, rfl⟩, by simpa using Finset.card_le_univ S⟩
  refine ⟨(Finset.mem_filter.mp hSF).2, ?_⟩
  intro T hT hST
  exact hSmax (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩) hST

theorem R02_threshold_upper (c : ℝ) (n : ℕ) :
    cliqueThreshold c n ≤ n + 1 := by
  apply Nat.sInf_le
  intro G hG
  obtain ⟨k, hk, hkn⟩ := exists_clique_size G
  have h := hG k hk
  have h' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  push_cast at h
  linarith

theorem R02_threshold_bounds_from_witness
    (c ε : ℝ) (_hc : 0 < c) (_hc1 : c < 1) (_he : 0 < ε)
    (hw : ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      AllMaximalCliquesAtLeast G (ε * (n : ℝ)) ∧
      (1 - c) * (n : ℝ) < (G.cliqueTransversalNumber : ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      ε * (n : ℝ) < (cliqueThreshold c n : ℝ) ∧ cliqueThreshold c n ≤ n + 1 := by
  filter_upwards [hw] with n h
  obtain ⟨G, hG, hτ⟩ := h
  refine ⟨?_, R02_threshold_upper c n⟩
  let K : Set ℕ := {k | ∀ H : SimpleGraph (Fin n), AllMaximalCliquesAtLeast H (k : ℝ) →
    (H.cliqueTransversalNumber : ℝ) < (1 - c) * (n : ℝ)}
  have hK : K.Nonempty := by
    refine ⟨n + 1, ?_⟩
    intro H hH
    obtain ⟨k, hk, hkn⟩ := exists_clique_size H
    have hu := hH k hk
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast hkn
    push_cast at hu
    linarith
  have hmem := Nat.sInf_mem hK
  change cliqueThreshold c n ∈ K at hmem
  by_contra hn
  have hl := le_of_not_gt hn
  have hqual : AllMaximalCliquesAtLeast G (cliqueThreshold c n : ℝ) :=
    fun k hk => hl.trans (hG k hk)
  exact (not_lt_of_ge hτ.le) (hmem G hqual)

theorem R02_theta_of_T07
    (hT07 : ∀ c : ℝ, 0 < c → c < 1 →
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
        MISLower G (ε * (n : ℝ)) ∧ MISLower G 2 ∧ TauStrict G ((1 - c) * (n : ℝ))) :
    PartIITarget := by
  intro c hc hc1
  obtain ⟨ε, hε, hEv⟩ := hT07 c hc hc1
  have hw : ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      AllMaximalCliquesAtLeast G (ε * (n : ℝ)) ∧
      (1 - c) * (n : ℝ) < (G.cliqueTransversalNumber : ℝ) := by
    filter_upwards [hEv] with n hn
    obtain ⟨G, hMIS, h2, hTau⟩ := hn
    obtain ⟨hB1, _, hB3⟩ := B02_complement_bridge G h2
    exact ⟨Gᶜ, (hB1 _).mp hMIS, (hB3 _).mp hTau⟩
  have hb := R02_threshold_bounds_from_witness c ε hc hc1 hε hw
  refine ⟨?_, ?_⟩
  · refine Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hu : (cliqueThreshold c n : ℝ) ≤ (n : ℝ) + 1 := by
      exact_mod_cast R02_threshold_upper c n
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simp only [PartIIAnswer]
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    linarith
  · refine Asymptotics.isBigO_iff.mpr ⟨ε⁻¹, ?_⟩
    filter_upwards [hb] with n hn
    simp only [PartIIAnswer]
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hmul : ε * (n : ℝ) ≤ (cliqueThreshold c n : ℝ) := hn.1.le
    calc (n : ℝ) = ε⁻¹ * (ε * (n : ℝ)) := by field_simp
      _ ≤ ε⁻¹ * (cliqueThreshold c n : ℝ) := mul_le_mul_of_nonneg_left hmul (by positivity)

end JSP496
