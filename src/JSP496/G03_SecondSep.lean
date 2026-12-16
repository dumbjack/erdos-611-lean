module

public import JSP496.G02_Grid

@[expose] public section

/- G03: Second separation — cross-placement distinct-color guard conflict edges at shared
   leaf positions, preserving the induced subgraph on every placement. -/

namespace JSP496

namespace GridParams

variable (g : GridParams)

/-- Cross-placement distinct-color conflict adjacency between physical guards at a shared
    leaf position `x` that hosts blocks in both `p₁` and `p₂` (`p₁ ≠ p₂`). -/
def extraAdj {lc : ℕ} {gc : Fin g.b → ℕ} :
    g.GridVertex lc gc → g.GridVertex lc gc → Prop
  | .guard c₁ y₁ k₁ _, .guard c₂ y₂ k₂ _ =>
      c₁ ≠ c₂ ∧ ∃ p₁ p₂ : Fin g.t, p₁ ≠ p₂ ∧ ∃ x : g.Pt,
        g.isBlock p₁ x ∧ g.isBlock p₂ x ∧
        g.guardAddr p₁ x c₁ = (c₁, y₁, k₁) ∧
        g.guardAddr p₂ x c₂ = (c₂, y₂, k₂)
  | _, _ => False

theorem extraAdj_symm {lc : ℕ} {gc : Fin g.b → ℕ} {u v : g.GridVertex lc gc}
    (h : g.extraAdj u v) : g.extraAdj v u := by
  cases u with
  | leaf _ _ _ => cases h
  | guard c₁ y₁ k₁ i₁ =>
    cases v with
    | leaf _ _ _ => cases h
    | guard c₂ y₂ k₂ i₂ =>
      rcases h with ⟨hc, p₁, p₂, hp, x, hx₁, hx₂, ha₁, ha₂⟩
      exact ⟨hc.symm, p₂, p₁, hp.symm, x, hx₂, hx₁, ha₂, ha₁⟩

theorem extraAdj_irrefl {lc : ℕ} {gc : Fin g.b → ℕ} (u : g.GridVertex lc gc) :
    ¬ g.extraAdj u u := by
  cases u with
  | leaf _ _ _ => intro h; exact h
  | guard c y k i => rintro ⟨hc, _⟩; exact hc rfl

/-- No second-separation conflict edge has both endpoints inside any single placement `q`. -/
theorem not_extraAdj_of_inPlacement {lc : ℕ} {gc : Fin g.b → ℕ} {q : Fin g.t}
    {u v : g.GridVertex lc gc} (hu : g.inPlacement q u) (hv : g.inPlacement q v)
    (hadj : g.extraAdj u v) : False := by
  cases u with
  | leaf _ _ _ => cases hadj
  | guard c₁ y₁ k₁ i₁ =>
    cases v with
    | leaf _ _ _ => cases hadj
    | guard c₂ y₂ k₂ i₂ =>
      rcases hadj with ⟨hc, p₁, p₂, hp, x, hx₁, hx₂, ha₁, ha₂⟩
      have hg₁ : g.guardInPlacement q (g.guardAddr p₁ x c₁) := ha₁.symm ▸ hu
      have hg₂ : g.guardInPlacement q (g.guardAddr p₂ x c₂) := ha₂.symm ▸ hv
      by_cases h1 : p₁ = q
      · subst h1
        exact g.not_block_and_guard_other hp.symm hx₁ hg₂
      · by_cases h2 : p₂ = q
        · subst h2
          exact g.not_block_and_guard_other hp hx₂ hg₁
        · exact g.not_two_guards_other h1 h2 hc hg₁ hg₂

/-- Full grid graph: `baseGraph` plus second-separation cross-placement guard conflicts. -/
def fullGraph {lc : ℕ} {gc : Fin g.b → ℕ} (H : SimpleGraph (LocalVertex g.b lc gc))
    (π : Fin g.t → g.Pt → BlockPerm g.b lc gc) : SimpleGraph (g.GridVertex lc gc) where
  Adj u v := (g.baseGraph H π).Adj u v ∨ g.extraAdj u v
  symm := ⟨fun _ _ h => h.elim (fun h1 => Or.inl h1.symm) (fun h2 => Or.inr (g.extraAdj_symm h2))⟩
  loopless := ⟨fun u h => h.elim (fun h1 => (g.baseGraph H π).loopless.irrefl u h1)
    (g.extraAdj_irrefl u)⟩

/-- **G03 (Second Separation):** Restricting `fullGraph` to any placement `q` yields exactly
    the disjoint union of its embedded copies of `H`, matching `first_separation`. -/
theorem second_separation {lc : ℕ} {gc : Fin g.b → ℕ}
    {H : SimpleGraph (LocalVertex g.b lc gc)} (hH : ValidLocalGraph H)
    (π : Fin g.t → g.Pt → BlockPerm g.b lc gc)
    {q : Fin g.t} {x₁ x₂ : g.Pt} (hx₁ : g.isBlock q x₁) (hx₂ : g.isBlock q x₂)
    (w₁ w₂ : LocalVertex g.b lc gc) :
    (g.fullGraph H π).Adj (g.blockEmbed q x₁ (π q x₁) w₁) (g.blockEmbed q x₂ (π q x₂) w₂) ↔
      x₁ = x₂ ∧ H.Adj w₁ w₂ := by
  constructor
  · rintro (hbase | hextra)
    · exact (g.first_separation hH π hx₁ hx₂ w₁ w₂).mp hbase
    · have hu : g.inPlacement q (g.blockEmbed q x₁ (π q x₁) w₁) :=
        (g.inPlacement_iff_exists_inBlock q _).mpr ⟨x₁, g.blockEmbed_inBlock hx₁ _ _⟩
      have hv : g.inPlacement q (g.blockEmbed q x₂ (π q x₂) w₂) :=
        (g.inPlacement_iff_exists_inBlock q _).mpr ⟨x₂, g.blockEmbed_inBlock hx₂ _ _⟩
      exact (g.not_extraAdj_of_inPlacement hu hv hextra).elim
  · intro h
    exact Or.inl ((g.first_separation hH π hx₁ hx₂ w₁ w₂).mpr h)

/-- Single-block restriction of `fullGraph` via `blockEmbed` is an exact isomorphism with `H`. -/
theorem fullGraph_adj_blockEmbed {lc : ℕ} {gc : Fin g.b → ℕ}
    {H : SimpleGraph (LocalVertex g.b lc gc)} (hH : ValidLocalGraph H)
    (π : Fin g.t → g.Pt → BlockPerm g.b lc gc)
    {q : Fin g.t} {x : g.Pt} (hx : g.isBlock q x) (w₁ w₂ : LocalVertex g.b lc gc) :
    (g.fullGraph H π).Adj (g.blockEmbed q x (π q x) w₁) (g.blockEmbed q x (π q x) w₂) ↔
      H.Adj w₁ w₂ := by
  simpa using g.second_separation hH π hx hx w₁ w₂

/-- Two distinct placements sharing a leaf position `x` have a complete bipartite conflict
    between guards of distinct colors. -/
theorem fullGraph_extra_cross_placement {lc : ℕ} {gc : Fin g.b → ℕ}
    (H : SimpleGraph (LocalVertex g.b lc gc))
    (π : Fin g.t → g.Pt → BlockPerm g.b lc gc)
    {p₁ p₂ : Fin g.t} (hp : p₁ ≠ p₂) {x : g.Pt} (hx₁ : g.isBlock p₁ x) (hx₂ : g.isBlock p₂ x)
    {c₁ c₂ : Fin g.b} (hc : c₁ ≠ c₂) {y₁ y₂ : g.Pt} {k₁ k₂ : Fin g.L}
    (ha₁ : g.guardAddr p₁ x c₁ = (c₁, y₁, k₁))
    (ha₂ : g.guardAddr p₂ x c₂ = (c₂, y₂, k₂))
    (i₁ : Fin (gc c₁)) (i₂ : Fin (gc c₂)) :
    (g.fullGraph H π).Adj (.guard c₁ y₁ k₁ i₁) (.guard c₂ y₂ k₂ i₂) :=
  Or.inr ⟨hc, p₁, p₂, hp, x, hx₁, hx₂, ha₁, ha₂⟩

/-- Convenience predicate: is a physical vertex a leaf? -/
def GridVertex.isLeaf {lc : ℕ} {gc : Fin g.b → ℕ} : g.GridVertex lc gc → Prop
  | .leaf _ _ _ => True
  | .guard _ _ _ _ => False

/-- Color of a physical grid vertex (in `Fin b`). -/
def GridVertex.color {lc : ℕ} {gc : Fin g.b → ℕ} : g.GridVertex lc gc → Fin g.b
  | .leaf _ c _ => c
  | .guard c _ _ _ => c

/-- All physical leaves form an independent set in `fullGraph`. -/
theorem fullGraph_leaves_indep {lc : ℕ} {gc : Fin g.b → ℕ}
    {H : SimpleGraph (LocalVertex g.b lc gc)} (hH : ValidLocalGraph H)
    (π : Fin g.t → g.Pt → BlockPerm g.b lc gc)
    (x₁ x₂ : g.Pt) (c₁ c₂ : Fin g.b) (i₁ i₂ : Fin lc) :
    ¬ (g.fullGraph H π).Adj (.leaf x₁ c₁ i₁) (.leaf x₂ c₂ i₂) := by
  rintro (⟨p, x, _, w₁, w₂, hadj, he₁, he₂⟩ | hextra)
  · rcases w₁ with ⟨a₁, j₁⟩ | ⟨a₁, j₁⟩ <;> rcases w₂ with ⟨a₂, j₂⟩ | ⟨a₂, j₂⟩
    · exact hH.1 a₁ j₁ a₂ j₂ hadj
    · cases he₂
    · cases he₁
    · cases he₁
  · exact hextra

/-- Each guard color class is an independent set in `fullGraph`. -/
theorem fullGraph_guard_color_indep {lc : ℕ} {gc : Fin g.b → ℕ}
    {H : SimpleGraph (LocalVertex g.b lc gc)} (hH : ValidLocalGraph H)
    (π : Fin g.t → g.Pt → BlockPerm g.b lc gc)
    (c : Fin g.b) (y₁ y₂ : g.Pt) (k₁ k₂ : Fin g.L) (i₁ i₂ : Fin (gc c)) :
    ¬ (g.fullGraph H π).Adj (.guard c y₁ k₁ i₁) (.guard c y₂ k₂ i₂) := by
  rintro (⟨p, x, _, w₁, w₂, hadj, he₁, he₂⟩ | ⟨hc, _⟩)
  · rcases w₁ with ⟨a₁, j₁⟩ | ⟨a₁, j₁⟩ <;> rcases w₂ with ⟨a₂, j₂⟩ | ⟨a₂, j₂⟩
    · cases he₁
    · cases he₁
    · cases he₂
    · simp only [blockEmbed, GridVertex.guard.injEq] at he₁ he₂
      rcases he₁ with ⟨rfl, _, _, _⟩
      rcases he₂ with ⟨rfl, _, _, _⟩
      exact hH.2.1 _ j₁ j₂ hadj
  · exact hc rfl

/-- Exact characterization of leaf-guard adjacency in `fullGraph`. -/
theorem fullGraph_leaf_guard_adj_iff {lc : ℕ} {gc : Fin g.b → ℕ}
    {H : SimpleGraph (LocalVertex g.b lc gc)} (hH : ValidLocalGraph H)
    (π : Fin g.t → g.Pt → BlockPerm g.b lc gc)
    (x : g.Pt) (c : Fin g.b) (i : Fin lc)
    (c' : Fin g.b) (y : g.Pt) (k : Fin g.L) (j : Fin (gc c')) :
    (g.fullGraph H π).Adj (.leaf x c i) (.guard c' y k j) ↔
      c = c' ∧ ∃ p : Fin g.t, g.isBlock p x ∧
        g.guardAddr p x c' = (c', y, k) ∧
        H.Adj (Sum.inl (c, (π p x).leaf c |>.symm i))
              (Sum.inr ⟨c', (π p x).guard c' |>.symm j⟩) := by
  constructor
  · rintro (⟨p, x', hxp, w₁, w₂, hadj, he₁, he₂⟩ | hextra)
    · rcases w₁ with ⟨a₁, r₁⟩ | ⟨a₁, r₁⟩ <;> rcases w₂ with ⟨a₂, r₂⟩ | ⟨a₂, r₂⟩
      · cases he₂
      · simp only [blockEmbed, GridVertex.leaf.injEq] at he₁
        simp only [blockEmbed, GridVertex.guard.injEq] at he₂
        rcases he₁ with ⟨rfl, rfl, rfl⟩
        rcases he₂ with ⟨rfl, rfl, rfl, hj⟩
        have hj' : (π p x').guard a₂ r₂ = j := eq_of_heq hj
        subst hj'
        exact ⟨hH.2.2 a₁ r₁ a₂ r₂ hadj, p, hxp, rfl, by simpa using hadj⟩
      · cases he₁
      · cases he₁
    · exact hextra.elim
  · rintro ⟨_, p, hxp, haddr, hadj⟩
    have hy : g.guardPt p x c' = y := congrArg (fun a => a.2.1) haddr
    have hk : g.binFin p x = k := congrArg (fun a => a.2.2) haddr
    refine Or.inl ⟨p, x, hxp, Sum.inl (c, ((π p x).leaf c).symm i),
      Sum.inr ⟨c', ((π p x).guard c').symm j⟩, hadj, ?_, ?_⟩
    · simp [blockEmbed]
    · simp [blockEmbed, hy, hk]

/-- Any leaf-guard edge in `fullGraph` connects a leaf and guard of the same color. -/
theorem fullGraph_leaf_guard_same_color {lc : ℕ} {gc : Fin g.b → ℕ}
    {H : SimpleGraph (LocalVertex g.b lc gc)} (hH : ValidLocalGraph H)
    (π : Fin g.t → g.Pt → BlockPerm g.b lc gc)
    {x : g.Pt} {c c' : Fin g.b} {i : Fin lc} {y : g.Pt} {k : Fin g.L} {j : Fin (gc c')}
    (hadj : (g.fullGraph H π).Adj (.leaf x c i) (.guard c' y k j)) : c = c' :=
  ((g.fullGraph_leaf_guard_adj_iff hH π x c i c' y k j).mp hadj).1

/-- `fullGraph` is `(b + 1)`-partite (one leaf part and `b` guard color parts). -/
theorem fullGraph_multipartite {lc : ℕ} {gc : Fin g.b → ℕ}
    {H : SimpleGraph (LocalVertex g.b lc gc)} (hH : ValidLocalGraph H)
    (π : Fin g.t → g.Pt → BlockPerm g.b lc gc) :
    Multipartite (g.fullGraph H π) (g.b + 1) := by
  refine ⟨fun v => match v with
    | .leaf _ _ _ => ⟨g.b, Nat.lt_succ_self g.b⟩
    | .guard c _ _ _ => ⟨c.val, Nat.lt_succ_of_lt c.isLt⟩, ?_⟩
  intro u v hadj heq
  cases u with
  | leaf x₁ c₁ i₁ =>
    cases v with
    | leaf x₂ c₂ i₂ => exact g.fullGraph_leaves_indep hH π x₁ x₂ c₁ c₂ i₁ i₂ hadj
    | guard c₂ y₂ k₂ i₂ =>
      have : g.b = c₂.val := congrArg Fin.val heq
      omega
  | guard c₁ y₁ k₁ i₁ =>
    cases v with
    | leaf x₂ c₂ i₂ =>
      have : c₁.val = g.b := congrArg Fin.val heq
      omega
    | guard c₂ y₂ k₂ i₂ =>
      have hval : c₁.val = c₂.val := by simpa using congrArg Fin.val heq
      have : c₁ = c₂ := Fin.ext hval
      subst this
      exact g.fullGraph_guard_color_indep hH π c₁ y₁ y₂ k₁ k₂ i₁ i₂ hadj

/-- Choosing a subset `S_x` inside every block `x ∈ blocks q` of a placement `q` yields
    a subset of `GridVertex` contained in `inPlacement q`, independent whenever each `S_x`
    is independent, and dominating all of `inPlacement q` whenever each `S_x` is an MIS. -/
theorem placement_union_mis {lc : ℕ} {gc : Fin g.b → ℕ}
    {H : SimpleGraph (LocalVertex g.b lc gc)} (hH : ValidLocalGraph H)
    (π : Fin g.t → g.Pt → BlockPerm g.b lc gc)
    {q : Fin g.t} (J : Finset g.Pt) (hJ : ∀ x ∈ J, g.isBlock q x)
    (S : g.Pt → Finset (LocalVertex g.b lc gc))
    (hS : ∀ x ∈ J, MIS H (S x)) :
    let U : Finset (g.GridVertex lc gc) :=
      J.biUnion fun x => (S x).image (g.blockEmbed q x (π q x))
    (∀ v ∈ U, ∃ x ∈ J, g.inBlock q x v) ∧
    Indep (g.fullGraph H π) U ∧
    (∀ x ∈ J, ∀ v : g.GridVertex lc gc, g.inBlock q x v → v ∉ U →
      ∃ u ∈ U, (g.fullGraph H π).Adj u v) := by
  classical
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    rw [Finset.mem_biUnion] at hv
    obtain ⟨x, hxJ, hvx⟩ := hv
    rw [Finset.mem_image] at hvx
    obtain ⟨w, _, rfl⟩ := hvx
    exact ⟨x, hxJ, g.blockEmbed_inBlock (hJ x hxJ) _ _⟩
  · intro u hu v hv hadj
    rw [Finset.mem_biUnion] at hu hv
    obtain ⟨x₁, hx₁J, hux₁⟩ := hu
    obtain ⟨x₂, hx₂J, hvx₂⟩ := hv
    rw [Finset.mem_image] at hux₁ hvx₂
    obtain ⟨w₁, hw₁, rfl⟩ := hux₁
    obtain ⟨w₂, hw₂, rfl⟩ := hvx₂
    rcases (g.second_separation hH π (hJ x₁ hx₁J) (hJ x₂ hx₂J) w₁ w₂).mp hadj with ⟨rfl, hadjH⟩
    exact (hS x₁ hx₁J).1 w₁ hw₁ w₂ hw₂ hadjH
  · intro x hxJ v hv hvU
    obtain ⟨w, rfl⟩ := g.exists_preimage_inBlock (π q x) hv
    have hw : w ∉ S x := fun h => hvU (Finset.mem_biUnion.mpr
      ⟨x, hxJ, Finset.mem_image_of_mem _ h⟩)
    obtain ⟨w', hw', hadjH⟩ := (hS x hxJ).2 w hw
    exact ⟨g.blockEmbed q x (π q x) w',
      Finset.mem_biUnion.mpr ⟨x, hxJ, Finset.mem_image_of_mem _ hw'⟩,
      (g.fullGraph_adj_blockEmbed hH π (hJ x hxJ) w' w).mpr hadjH⟩

/-- For every subset `T` of physical grid vertices, if a subset `T` does NOT hit the embedded
    copy of `H` in block `(q, x)` (i.e. its pullback does not hit `H`), there is a local MIS
    whose embedded image is disjoint from `T`. -/
theorem exists_block_mis_disjoint {lc : ℕ} {gc : Fin g.b → ℕ}
    {H : SimpleGraph (LocalVertex g.b lc gc)}
    {q : Fin g.t} {x : g.Pt} {π : BlockPerm g.b lc gc}
    {T : Finset (g.GridVertex lc gc)}
    (hnot : ¬ Hits H (Finset.univ.filter fun w => g.blockEmbed q x π w ∈ T)) :
    ∃ S : Finset (LocalVertex g.b lc gc), MIS H S ∧
      Disjoint (S.image (g.blockEmbed q x π)) T := by
  classical
  unfold Hits at hnot
  push Not at hnot
  obtain ⟨S, hS, hmiss⟩ := hnot
  refine ⟨S, hS, Finset.disjoint_left.mpr ?_⟩
  intro v hvS hvT
  rw [Finset.mem_image] at hvS
  obtain ⟨w, hwS, rfl⟩ := hvS
  have := hmiss w hwS
  exact this (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvT⟩)

end GridParams

end JSP496
