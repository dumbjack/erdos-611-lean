module

public import JSP496.Basic

@[expose] public section

namespace JSP496

variable {n N : ℕ} (G : SimpleGraph (Fin n)) (G' : SimpleGraph (Fin N))
variable (φ : Fin N → Fin n)

def twinPull (S : Finset (Fin n)) : Finset (Fin N) :=
  Finset.univ.filter fun v => φ v ∈ S

theorem mem_twinPull (S : Finset (Fin n)) (v : Fin N) :
    v ∈ twinPull φ S ↔ φ v ∈ S := by
  simp [twinPull]

theorem mis_image (hs : Function.Surjective φ)
    (ha : ∀ u v, G'.Adj u v ↔ G.Adj (φ u) (φ v))
    (I : Finset (Fin N)) (hI : MIS G' I) :
    MIS G (I.image φ) := by
  classical
  refine ⟨?_, ?_⟩
  · intro a ha' b hb' hab
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb'
    exact hI.1 u hu v hv ((ha u v).mpr hab)
  · intro a hnot
    obtain ⟨v, hv⟩ := hs a
    have hvI : v ∉ I := fun h => hnot (Finset.mem_image.mpr ⟨v, h, hv⟩)
    obtain ⟨u, hu, huv⟩ := hI.2 v hvI
    refine ⟨φ u, Finset.mem_image_of_mem φ hu, ?_⟩
    simpa [hv] using (ha u v).mp huv

theorem mis_pull (hs : Function.Surjective φ)
    (ha : ∀ u v, G'.Adj u v ↔ G.Adj (φ u) (φ v))
    (S : Finset (Fin n)) (hS : MIS G S) :
    MIS G' (twinPull φ S) := by
  refine ⟨?_, ?_⟩
  · intro u hu v hv huv
    exact hS.1 (φ u) ((mem_twinPull φ S u).mp hu)
      (φ v) ((mem_twinPull φ S v).mp hv) ((ha u v).mp huv)
  · intro v hv
    have hvS : φ v ∉ S := fun h => hv ((mem_twinPull φ S v).mpr h)
    obtain ⟨a, haS, hadj⟩ := hS.2 (φ v) hvS
    obtain ⟨u, hu⟩ := hs a
    refine ⟨u, (mem_twinPull φ S u).mpr (hu.symm ▸ haS), (ha u v).mpr ?_⟩
    simpa [hu] using hadj

theorem mem_mis_of_image (ha : ∀ u v, G'.Adj u v ↔ G.Adj (φ u) (φ v))
    (I : Finset (Fin N)) (hI : MIS G' I)
    (v : Fin N) (hv : φ v ∈ I.image φ) : v ∈ I := by
  classical
  by_contra hn
  obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp hv
  obtain ⟨u, hu, huv⟩ := hI.2 v hn
  have h' : G.Adj (φ u) (φ w) := by
    rw [hwv]
    exact (ha u v).mp huv
  exact hI.1 u hu w hw ((ha u w).mpr h')

theorem hits_image (hs : Function.Surjective φ)
    (ha : ∀ u v, G'.Adj u v ↔ G.Adj (φ u) (φ v))
    (T : Finset (Fin N)) (hT : Hits G' T) :
    Hits G (T.image φ) := by
  intro S hS
  obtain ⟨v, hv, hvT⟩ := hT (twinPull φ S) (mis_pull G G' φ hs ha S hS)
  exact ⟨φ v, (mem_twinPull φ S v).mp hv, Finset.mem_image_of_mem φ hvT⟩

theorem hits_section (hs : Function.Surjective φ)
    (ha : ∀ u v, G'.Adj u v ↔ G.Adj (φ u) (φ v))
    (T : Finset (Fin n)) (hT : Hits G T)
    (ψ : Fin n → Fin N) (hψ : ∀ x, φ (ψ x) = x) :
    Hits G' (T.image ψ) := by
  intro I hI
  obtain ⟨x, hxI, hxT⟩ := hT (I.image φ) (mis_image G G' φ hs ha I hI)
  refine ⟨ψ x, mem_mis_of_image G G' φ ha I hI (ψ x) ?_,
    Finset.mem_image_of_mem ψ hxT⟩
  simpa [hψ x] using hxI

theorem B03_twins_lower (hs : Function.Surjective φ)
    (ha : ∀ u v, G'.Adj u v ↔ G.Adj (φ u) (φ v)) :
    (∀ r, MISLower G r → MISLower G' r) ∧
    (∀ r, TauLower G r ↔ TauLower G' r) ∧
    (∀ r, TauStrict G r ↔ TauStrict G' r) ∧
    (∀ s, Multipartite G s → Multipartite G' s) := by
  classical
  have ⟨ψ, hψ⟩ : ∃ ψ : Fin n → Fin N, ∀ x, φ (ψ x) = x := by
    choose ψ hψ using hs; exact ⟨ψ, hψ⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r h I hI
    have hc : ((I.image φ).card : ℝ) ≤ (I.card : ℝ) := by
      exact_mod_cast Finset.card_image_le
    exact (h _ (mis_image G G' φ hs ha I hI)).trans hc
  · intro r
    constructor
    · intro h T hT
      have hc : ((T.image φ).card : ℝ) ≤ (T.card : ℝ) := by
        exact_mod_cast Finset.card_image_le
      exact (h _ (hits_image G G' φ hs ha T hT)).trans hc
    · intro h T hT
      have hc : ((T.image ψ).card : ℝ) ≤ (T.card : ℝ) := by
        exact_mod_cast Finset.card_image_le
      exact (h _ (hits_section G G' φ hs ha T hT ψ hψ)).trans hc
  · intro r
    constructor
    · intro h T hT
      have hc : ((T.image φ).card : ℝ) ≤ (T.card : ℝ) := by
        exact_mod_cast Finset.card_image_le
      exact (h _ (hits_image G G' φ hs ha T hT)).trans_le hc
    · intro h T hT
      have hc : ((T.image ψ).card : ℝ) ≤ (T.card : ℝ) := by
        exact_mod_cast Finset.card_image_le
      exact (h _ (hits_section G G' φ hs ha T hT ψ hψ)).trans_le hc
  · intro s h
    obtain ⟨col, hcol⟩ := h
    exact ⟨col ∘ φ, fun u v huv => hcol _ _ ((ha u v).mp huv)⟩

/-- Construct a twin expansion along any surjection `φ : Fin N → Fin n`. -/
def twinGraph : SimpleGraph (Fin N) where
  Adj u v := G.Adj (φ u) (φ v)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => G.loopless.irrefl (φ u) h⟩

/-- Concrete padding: given `0 < n ≤ N`, extend `G` on `Fin n` to `Fin N` by clamping
    excess indices to `⟨0, hn⟩`, preserving `MISLower`, `TauLower`, `TauStrict`, `Multipartite`. -/
theorem B03_pad_to_larger (hn : 0 < n) (hle : n ≤ N) :
    ∃ G' : SimpleGraph (Fin N),
      (∀ r, MISLower G r → MISLower G' r) ∧
      (∀ r, TauLower G r ↔ TauLower G' r) ∧
      (∀ r, TauStrict G r ↔ TauStrict G' r) ∧
      (∀ s, Multipartite G s → Multipartite G' s) := by
  let φ : Fin N → Fin n := fun i => if h : i.val < n then ⟨i.val, h⟩ else ⟨0, hn⟩
  have hs : Function.Surjective φ := by
    intro x
    refine ⟨⟨x.val, lt_of_lt_of_le x.isLt hle⟩, ?_⟩
    simp [φ, x.isLt]
  exact ⟨twinGraph G φ, B03_twins_lower G (twinGraph G φ) φ hs (fun _ _ => Iff.rfl)⟩

end JSP496
