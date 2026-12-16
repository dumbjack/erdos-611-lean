module

public import JSP496.Twins
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.Pigeonhole

@[expose] public section

/- T02: Balanced multipartite twin padding and `2u`-clique blowup.
   Matches `THRESHOLD.md` §§"Padding" and "The local graph on an edge",
   and `Blueprint/JSP496-T02-*.v0.md`. -/

namespace JSP496

open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-- Refine any proper `s`-coloring of a graph on `Fin m` (`s ≤ m`) to a surjective
    proper `s`-coloring by reassigning one vertex from a repeated color class to an
    unused color at each step. -/
theorem exists_surjective_coloring {m s : ℕ} (H : SimpleGraph (Fin m))
    (hsm : s ≤ m) (hmp : Multipartite H s) :
    ∃ col : Fin m → Fin s, Function.Surjective col ∧ ∀ u v, H.Adj u v → col u ≠ col v := by
  obtain ⟨col₀, hcol₀⟩ := hmp
  suffices h : ∀ d : ℕ, ∀ col : Fin m → Fin s,
      (∀ u v, H.Adj u v → col u ≠ col v) →
      s - (Finset.univ.image col).card ≤ d →
      ∃ col' : Fin m → Fin s, Function.Surjective col' ∧ ∀ u v, H.Adj u v → col' u ≠ col' v by
    exact h s col₀ hcol₀ (Nat.sub_le _ _)
  intro d
  induction d with
  | zero =>
    intro col hcol hd
    refine ⟨col, ?_, hcol⟩
    have hcard : (Finset.univ.image col).card = (Finset.univ : Finset (Fin s)).card := by
      have hle : (Finset.univ.image col).card ≤ s := by
        simpa using Finset.card_le_univ (Finset.univ.image col)
      rw [Finset.card_univ, Fintype.card_fin]; omega
    have heq : Finset.univ.image col = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard.ge
    intro c
    have hc : c ∈ Finset.univ.image col := heq ▸ Finset.mem_univ c
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨v, rfl⟩
  | succ d ih =>
    intro col hcol hd
    by_cases hsurj : Function.Surjective col
    · exact ⟨col, hsurj, hcol⟩
    · have ⟨c₀, hc₀⟩ : ∃ c₀ : Fin s, ∀ v : Fin m, col v ≠ c₀ := by
        unfold Function.Surjective at hsurj
        push Not at hsurj
        exact hsurj
      have him_lt : (Finset.univ.image col).card < (Finset.univ : Finset (Fin m)).card := by
        have hmem : c₀ ∉ Finset.univ.image col := by
          simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          exact hc₀
        have hlt : (Finset.univ.image col).card < (Finset.univ : Finset (Fin s)).card :=
          Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun heq => hmem (heq ▸ Finset.mem_univ _))
        simp only [Finset.card_univ, Fintype.card_fin] at hlt ⊢
        omega
      obtain ⟨v₁, _, v₂, _, hvne, hveq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to him_lt
        (fun v _ => Finset.mem_image_of_mem col (Finset.mem_univ v))
      let col₁ : Fin m → Fin s := fun v => if v = v₁ then c₀ else col v
      have hcol₁ : ∀ u v, H.Adj u v → col₁ u ≠ col₁ v := by
        intro u v huv
        dsimp only [col₁]
        by_cases hu : u = v₁ <;> by_cases hv : v = v₁
        · subst hu; subst hv; exact absurd huv (H.loopless.irrefl _)
        · rw [ite_eq_left hu, ite_eq_right hv]; exact (hc₀ v).symm
        · rw [ite_eq_right hu, ite_eq_left hv]; exact hc₀ u
        · rw [ite_eq_right hu, ite_eq_right hv]; exact hcol u v huv
      have hsub : insert c₀ (Finset.univ.image col) ⊆ Finset.univ.image col₁ := by
        intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hc'
        · exact Finset.mem_image.mpr ⟨v₁, Finset.mem_univ _, by simp [col₁]⟩
        · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hc'
          by_cases hv : v = v₁
          · subst hv
            exact Finset.mem_image.mpr ⟨v₂, Finset.mem_univ _, by simp [col₁, hvne.symm, hveq]⟩
          · exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, by simp [col₁, hv]⟩
      have hc₀_not : c₀ ∉ Finset.univ.image col := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact hc₀
      have hinc : (Finset.univ.image col).card + 1 ≤ (Finset.univ.image col₁).card := by
        simpa [Finset.card_insert_of_notMem hc₀_not] using Finset.card_le_card hsub
      exact ih col₁ hcol₁ (by omega)

/-- Every `s`-partite graph on `Fin m` (`s ≤ m`) lifts via independent twins to a balanced
    `s`-partite graph `H'` on `Fin s × Fin m` (each part `{c} × Fin m` independent of size `m`)
    preserving all `MISLower` and `TauLower` bounds. -/
theorem T02_balanced_pad {m s : ℕ} (H : SimpleGraph (Fin m))
    (hsm : s ≤ m) (hmp : Multipartite H s) :
    ∃ H' : SimpleGraph (Fin s × Fin m),
      (∀ c x y, ¬ H'.Adj (c, x) (c, y)) ∧
      (∀ r, MISLower H r → MISLower H' r) ∧
      (∀ r, TauLower H r → TauLower H' r) := by
  obtain ⟨col, hsurj, hcol⟩ := exists_surjective_coloring H hsm hmp
  -- For each color `c`, pick a surjection `Fin m → {v : Fin m // col v = c}`.
  have hpart : ∀ c : Fin s, ∃ f : Fin m → Fin m,
      (∀ x, col (f x) = c) ∧ (∀ v, col v = c → ∃ x, f x = v) := by
    intro c
    obtain ⟨v₀, hv₀⟩ := hsurj c
    refine ⟨fun x => if col x = c then x else v₀, ?_, ?_⟩
    · intro x
      by_cases hx : col x = c
      · simp [hx]
      · simp [hx, hv₀]
    · intro v hv
      exact ⟨v, by simp [hv]⟩
  choose f hfcol hfsurj using hpart
  let φ : Fin s × Fin m → Fin m := fun p => f p.1 p.2
  have hφ_surj : Function.Surjective φ := by
    intro v
    obtain ⟨x, hx⟩ := hfsurj (col v) v rfl
    exact ⟨(col v, x), hx⟩
  let e : Fin (s * m) ≃ Fin s × Fin m := finProdFinEquiv.symm
  let φ₀ : Fin (s * m) → Fin m := φ ∘ e
  let G₀ : SimpleGraph (Fin (s * m)) := twinGraph H φ₀
  let H' : SimpleGraph (Fin s × Fin m) :=
    { Adj := fun p q => H.Adj (φ p) (φ q)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun p h => H.loopless.irrefl (φ p) h⟩ }
  have hB03 := B03_twins_lower H G₀ φ₀ (hφ_surj.comp e.surjective) (fun _ _ => Iff.rfl)
  have he_adj : ∀ u v, H'.Adj (e u) (e v) ↔ G₀.Adj u v := fun _ _ => Iff.rfl
  refine ⟨H', ?_, ?_, ?_⟩
  · intro c x y hadj
    exact hcol _ _ hadj ((hfcol c x).trans (hfcol c y).symm)
  · intro r hr I hI
    let I₀ : Finset (Fin (s * m)) := I.map e.symm.toEmbedding
    have hI_eq : I₀.map e.toEmbedding = I := by
      ext p; simp [I₀]
    have hI₀ : MIS G₀ I₀ := (mis_map_equiv G₀ e H' he_adj I₀).mpr (hI_eq ▸ hI)
    have hle := hB03.1 r hr I₀ hI₀
    have hc : I₀.card = I.card := Finset.card_map _
    rwa [hc] at hle
  · intro r hr T hT
    let T₀ : Finset (Fin (s * m)) := T.map e.symm.toEmbedding
    have hT₀ : Hits G₀ T₀ := by
      intro S hS
      obtain ⟨p, hpS, hpT⟩ := hT (S.map e.toEmbedding) ((mis_map_equiv G₀ e H' he_adj S).mp hS)
      obtain ⟨u, huS, rfl⟩ := Finset.mem_map.mp hpS
      exact ⟨u, huS, Finset.mem_map.mpr ⟨e u, hpT, by simp⟩⟩
    have hle := (hB03.2.1 r).mp hr T₀ hT₀
    have hc : T₀.card = T.card := Finset.card_map _
    rwa [hc] at hle

/-- Fibre index type for the `2u`-clique blowup of an `s`-partite balanced graph:
    `k = s * 2 * u` fibres indexed by `(part, half, copy)`. -/
abbrev BlowupFibre (s u : ℕ) := Fin s × (Fin 2 × Fin u)

/-- Replace each vertex `(c, x)` of `H'` by a `2u`-clique indexed by `Fin 2 × Fin u`,
    joining distinct cliques completely iff their original vertices are adjacent in `H'`. -/
def cliqueBlowup {s m : ℕ} (u : ℕ) (H' : SimpleGraph (Fin s × Fin m)) :
    SimpleGraph (BlowupFibre s u × Fin m) where
  Adj a b :=
    H'.Adj (a.1.1, a.2) (b.1.1, b.2) ∨
      ((a.1.1, a.2) = (b.1.1, b.2) ∧ a.1.2 ≠ b.1.2)
  symm := ⟨fun _ _ h => h.elim (fun h1 => Or.inl h1.symm)
    (fun ⟨h1, h2⟩ => Or.inr ⟨h1.symm, h2.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun h1 => H'.loopless.irrefl _ h1) (fun ⟨_, h2⟩ => h2 rfl)⟩

/-- Each fibre `{α} × Fin m` of the clique blowup is independent when `H'` has independent parts. -/
theorem cliqueBlowup_fibre_indep {s m u : ℕ} (H' : SimpleGraph (Fin s × Fin m))
    (hpart : ∀ c x y, ¬ H'.Adj (c, x) (c, y))
    (α : BlowupFibre s u) (x y : Fin m) :
    ¬ (cliqueBlowup u H').Adj (α, x) (α, y) := by
  rintro (h1 | ⟨_, h2⟩)
  · exact hpart α.1 x y h1
  · exact h2 rfl

/-- Projecting a `MIS` of `cliqueBlowup u H'` onto `Fin s × Fin m` yields a `MIS` of `H'`. -/
theorem cliqueBlowup_mis_proj {s m u : ℕ} (H' : SimpleGraph (Fin s × Fin m)) (hu : 0 < u)
    (I : Finset (BlowupFibre s u × Fin m)) (hI : MIS (cliqueBlowup u H') I) :
    MIS H' (I.image fun a => (a.1.1, a.2)) := by
  refine ⟨?_, ?_⟩
  · intro p hp q hq hpq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
    exact hI.1 a ha b hb (Or.inl hpq)
  · intro p hp
    let a : BlowupFibre s u × Fin m := ((p.1, (0, ⟨0, hu⟩)), p.2)
    have ha : a ∉ I := fun h => hp (Finset.mem_image.mpr ⟨a, h, rfl⟩)
    obtain ⟨b, hb, hba⟩ := hI.2 a ha
    rcases hba with hadj | ⟨heq, _⟩
    · exact ⟨(b.1.1, b.2), Finset.mem_image_of_mem _ hb, hadj⟩
    · exfalso; exact hp (Finset.mem_image.mpr ⟨b, hb, heq⟩)

/-- In particular, `cliqueBlowup` preserves every `MISLower` bound. -/
theorem cliqueBlowup_misLower {s m u : ℕ} (H' : SimpleGraph (Fin s × Fin m)) (hu : 0 < u)
    {r : ℝ} (hr : MISLower H' r) :
    MISLower (cliqueBlowup u H') r := by
  intro I hI
  have hc : ((I.image fun a => (a.1.1, a.2)).card : ℝ) ≤ (I.card : ℝ) := by
    exact_mod_cast Finset.card_image_le
  exact (hr _ (cliqueBlowup_mis_proj H' hu I hI)).trans hc

/-- Selecting one arbitrary copy `pick v ∈ Fin 2 × Fin u` for each vertex `v` of a `MIS` `S`
    of `H'` lifts `S` to a `MIS` of `cliqueBlowup u H'`. -/
theorem cliqueBlowup_mis_lift {s m u : ℕ} (H' : SimpleGraph (Fin s × Fin m))
    (S : Finset (Fin s × Fin m)) (hS : MIS H' S)
    (pick : Fin s × Fin m → Fin 2 × Fin u) :
    MIS (cliqueBlowup u H') (S.image fun v => ((v.1, pick v), v.2)) := by
  refine ⟨?_, ?_⟩
  · intro a ha b hb
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hb
    rintro (hadj | ⟨heq, hne⟩)
    · exact hS.1 v hv w hw hadj
    · have hvw : v = w := Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)
      subst hvw; exact hne rfl
  · intro a ha
    let v : Fin s × Fin m := (a.1.1, a.2)
    by_cases hv : v ∈ S
    · refine ⟨((v.1, pick v), v.2), Finset.mem_image_of_mem _ hv, Or.inr ⟨rfl, ?_⟩⟩
      intro heq
      apply ha
      exact Finset.mem_image.mpr ⟨v, hv, Prod.ext (Prod.ext rfl heq) rfl⟩
    · obtain ⟨w, hw, hwv⟩ := hS.2 v hv
      exact ⟨((w.1, pick w), w.2), Finset.mem_image_of_mem _ hw, Or.inl hwv⟩

end JSP496
