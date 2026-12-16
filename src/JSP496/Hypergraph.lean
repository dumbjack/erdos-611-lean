module

public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace JSP496

def IncidenceGood (N k : ℕ) (ρ : ℝ) (E : Finset (Finset (Fin N))) : Prop :=
  (∀ e ∈ E, e.card = k) ∧
  (∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1) ∧
  (¬ ∃ e ∈ E, ∃ f ∈ E, ∃ g ∈ E,
    e ≠ f ∧ f ≠ g ∧ g ≠ e ∧
    ∃ x y z : Fin N, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
      x ∈ e ∧ y ∈ e ∧ y ∈ f ∧ z ∈ f ∧ z ∈ g ∧ x ∈ g) ∧
  (∀ U : Finset (Fin N), ρ * (N : ℝ) / 2 ≤ (U.card : ℝ) →
    2 * N ≤ (E.filter fun e => e ⊆ U).card)

/-- Two distinct points determine at most one hyperedge in a linear hypergraph. -/
theorem pair_edge_unique {V : Type*} [DecidableEq V]
    (E : Finset (Finset V))
    (hlin : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1)
    {e f : Finset V} (he : e ∈ E) (hf : f ∈ E)
    {x y : V} (hxy : x ≠ y)
    (hxe : x ∈ e) (hye : y ∈ e) (hxf : x ∈ f) (hyf : y ∈ f) :
    e = f := by
  by_contra hne
  have hsub : ({x, y} : Finset V) ⊆ e ∩ f := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hxe, hxf⟩
    · exact Finset.mem_inter.mpr ⟨hye, hyf⟩
  have hcard := Finset.card_le_card hsub
  have htwo : ({x, y} : Finset V).card = 2 := by simp [hxy]
  have hone := hlin e he f hf hne
  omega

/-- T05: linear hypergraph plus no Berge triangle implies any pairwise
    co-contained support of ≥ 2 distinct points lies in a unique hyperedge. -/
theorem T05_support_collapse {N k : ℕ} {ρ : ℝ}
    (E : Finset (Finset (Fin N))) (hE : IncidenceGood N k ρ E)
    (S : Finset (Fin N)) (hs : 2 ≤ S.card)
    (hp : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ e ∈ E, x ∈ e ∧ y ∈ e) :
    ∃! e : Finset (Fin N), e ∈ E ∧ S ⊆ e := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  obtain ⟨e, he, hxe, hye⟩ := hp x hx y hy hxy
  have hlin := hE.2.1
  have htriangle := hE.2.2.1
  have hsub : S ⊆ e := by
    intro z hz
    by_contra hze
    have hzx : z ≠ x := fun h => hze (h ▸ hxe)
    have hzy : z ≠ y := fun h => hze (h ▸ hye)
    obtain ⟨f, hf, hyf, hzf⟩ := hp y hy z hz hzy.symm
    obtain ⟨g, hg, hzg, hxg⟩ := hp z hz x hx hzx
    have hef : e ≠ f := fun h => hze (h.symm ▸ hzf)
    have hge : g ≠ e := fun h => hze (h ▸ hzg)
    have hfg : f ≠ g := by
      intro h
      have heg := pair_edge_unique E hlin he hg hxy hxe hye hxg (h ▸ hyf)
      exact hge heg.symm
    exact htriangle ⟨e, he, f, hf, g, hg, hef, hfg, hge, x, y, z, hxy, hzy.symm, hzx,
      hxe, hye, hyf, hzf, hzg, hxg⟩
  refine ⟨e, ⟨he, hsub⟩, ?_⟩
  intro f hf
  exact pair_edge_unique E hlin hf.1 he hxy (hf.2 hx) (hf.2 hy) hxe hye

end JSP496
