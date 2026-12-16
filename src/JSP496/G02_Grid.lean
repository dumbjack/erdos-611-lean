module

public import JSP496.G01_Placements

@[expose] public section

/- G02: Grid modular addressing, exact block counts, and first separation
   (`LINEAR-TRANSVERSALS.md` §A grid for reusing the same vertices). -/

namespace JSP496

open scoped BigOperators
open Filter

attribute [local instance] Classical.propDecidable

/-- Core parameters for the reuse grid `X = (ZMod Q)^d` with `Q = L * f`. -/
structure GridParams where
  b : ℕ
  L : ℕ
  f : ℕ
  d : ℕ
  t : ℕ
  S : Fin t → Finset (Fin d)
  hb : 4 ≤ b
  hL : L = b ^ 2
  hf : 0 < f
  hScard : ∀ p, (S p).card = f
  hSinter : ∀ p q, p ≠ q → 4 * L * (S p ∩ S q).card < f

namespace GridParams

variable (g : GridParams)

/-- Modulus `Q = L * f`. -/
def Q : ℕ := g.L * g.f

theorem four_mul_b_le_L : 4 * g.b ≤ g.L := by
  rw [g.hL]
  have := g.hb
  nlinarith

theorem sixteen_le_L : 16 ≤ g.L := by
  have := g.hb
  have := g.four_mul_b_le_L
  omega

theorem L_pos : 0 < g.L := by have := g.sixteen_le_L; omega

theorem Q_pos : 0 < g.Q := Nat.mul_pos g.L_pos g.hf

instance instNeZeroQ : NeZero g.Q := ⟨g.Q_pos.ne'⟩

/-- Ambient grid `X = (ZMod Q)^d`. -/
abbrev Pt := Fin g.d → ZMod g.Q

/-- Number of grid points `M = Q^d`. -/
def M : ℕ := g.Q ^ g.d

theorem card_Pt : Fintype.card g.Pt = g.M := by
  simp [Pt, M, ZMod.card]

theorem M_pos : 0 < g.M := Nat.pow_pos g.Q_pos

/-- Coordinate indicator vector `1_A` in `(ZMod Q)^d`. -/
def indVec (A : Finset (Fin g.d)) : g.Pt :=
  fun r => if r ∈ A then 1 else 0

/-- Sum of coordinates of `x` in `A`, modulo `Q`. -/
def subsetSum (A : Finset (Fin g.d)) (x : g.Pt) : ZMod g.Q :=
  ∑ r ∈ A, x r

/-- Bin index `⌊u.val / f⌋ ∈ {0, ..., L - 1}` for `u : ZMod Q`. -/
def binOf (u : ZMod g.Q) : ℕ := u.val / g.f

theorem binOf_lt (u : ZMod g.Q) : g.binOf u < g.L := by
  rw [binOf, Nat.div_lt_iff_lt_mul g.hf]
  have hu : u.val < g.Q := u.val_lt
  simpa [Q] using hu

/-- Bin of the `S p`-sum of `x`. -/
def bin (p : Fin g.t) (x : g.Pt) : ℕ := g.binOf (g.subsetSum (g.S p) x)

theorem bin_lt (p : Fin g.t) (x : g.Pt) : g.bin p x < g.L := g.binOf_lt _

/-- Bin as an element of `Fin L`. -/
def binFin (p : Fin g.t) (x : g.Pt) : Fin g.L := ⟨g.bin p x, g.bin_lt p x⟩

/-- Valid leaf bins `K = {2b + 2, ..., L - 2}`. -/
def validBin (k : ℕ) : Prop := 2 * g.b + 2 ≤ k ∧ k ≤ g.L - 2

theorem validBin_lt (k : ℕ) (hk : g.validBin k) : k < g.L := by
  have := g.sixteen_le_L; rcases hk with ⟨_, _⟩; omega

/-- Number of valid leaf bins `|K| = L - 2b - 3`. -/
def numValidBins : ℕ := g.L - 2 * g.b - 3

/-- Finset of valid leaf bins inside `Fin L`. -/
noncomputable def validBins : Finset (Fin g.L) :=
  Finset.univ.filter fun k => g.validBin k.val

theorem card_validBins : g.validBins.card = g.numValidBins := by
  have h1 : g.validBins.card = (Finset.Icc (2 * g.b + 2) (g.L - 2)).card := by
    refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
    · intro k hk
      rw [validBins, Finset.mem_filter] at hk
      exact Finset.mem_Icc.mpr hk.2
    · intro a _ b _ hab; exact Fin.ext hab
    · intro n hn
      have hnb : g.validBin n := Finset.mem_Icc.mp hn
      refine ⟨⟨n, g.validBin_lt n hnb⟩, ?_, rfl⟩
      rw [validBins, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hnb⟩
  rw [h1, Nat.card_Icc, numValidBins]
  have := g.hb; have := g.four_mul_b_le_L
  omega

/-- Predicate indicating `x` hosts a block in placement `p`. -/
def isBlock (p : Fin g.t) (x : g.Pt) : Prop := g.validBin (g.bin p x)

/-- Finset of leaf positions hosting a block in placement `p`. -/
noncomputable def blocks (p : Fin g.t) : Finset g.Pt :=
  Finset.univ.filter fun x => g.isBlock p x

/-- Exact number of blocks per placement: `a = (M / L) * |K|`. -/
def numBlocks : ℕ := (g.M / g.L) * g.numValidBins

theorem subsetSum_update (A : Finset (Fin g.d)) (x : g.Pt) {r₀ : Fin g.d} (hr₀ : r₀ ∈ A)
    (δ : ZMod g.Q) :
    g.subsetSum A (Function.update x r₀ (x r₀ + δ)) = g.subsetSum A x + δ := by
  unfold subsetSum
  rw [← Finset.add_sum_erase _ _ hr₀, ← Finset.add_sum_erase A x hr₀]
  have hrest : ∑ r ∈ A.erase r₀, Function.update x r₀ (x r₀ + δ) r =
      ∑ r ∈ A.erase r₀, x r := by
    apply Finset.sum_congr rfl
    intro r hr
    exact Function.update_of_ne (Finset.ne_of_mem_erase hr) _ _
  rw [hrest, Function.update_self]
  ring

theorem fiber_card_eq_zero (p : Fin g.t) (u : ZMod g.Q) :
    (Finset.univ.filter fun x : g.Pt => g.subsetSum (g.S p) x = u).card =
    (Finset.univ.filter fun x : g.Pt => g.subsetSum (g.S p) x = 0).card := by
  have hne : (g.S p).Nonempty := Finset.card_pos.mp (by rw [g.hScard p]; exact g.hf)
  obtain ⟨r₀, hr₀⟩ := hne
  refine Finset.card_bij (fun x _ => Function.update x r₀ (x r₀ - u)) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [show x r₀ - u = x r₀ + (-u) by ring, g.subsetSum_update _ _ hr₀, hx.2]
    ring
  · intro x _ y _ hxy
    funext r
    by_cases hr : r = r₀
    · subst hr
      have := congrFun hxy r
      simp only [Function.update_self] at this
      exact sub_left_injective this
    · have := congrFun hxy r
      simpa [Function.update_of_ne hr] using this
  · intro y hy
    rw [Finset.mem_filter] at hy
    refine ⟨Function.update y r₀ (y r₀ + u), ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [g.subsetSum_update _ _ hr₀, hy.2, zero_add]⟩
    · funext r
      by_cases hr : r = r₀
      · subst hr; simp
      · simp [Function.update_of_ne hr]

theorem card_blocks_mul_L (p : Fin g.t) :
    (g.blocks p).card * g.L = g.M * g.numValidBins := by
  let fiber : ZMod g.Q → Finset g.Pt := fun u =>
    Finset.univ.filter fun x : g.Pt => g.subsetSum (g.S p) x = u
  have hfib : ∀ u, (fiber u).card = (fiber 0).card := g.fiber_card_eq_zero p
  have hfib_disj : ∀ u v : ZMod g.Q, u ≠ v → Disjoint (fiber u) (fiber v) := by
    intro u v huv
    rw [Finset.disjoint_left]
    intro x hxu hxv
    rw [Finset.mem_filter] at hxu hxv
    exact huv (hxu.2.symm.trans hxv.2)
  have hM : g.M = g.Q * (fiber 0).card := by
    rw [← g.card_Pt]
    have hpart : (Finset.univ : Finset g.Pt) = Finset.univ.biUnion fiber := by
      ext x
      simp only [fiber, Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      exact ⟨g.subsetSum (g.S p) x, rfl⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (ZMod g.Q)) fiber :=
      fun u _ v _ huv => hfib_disj u v huv
    rw [← Finset.card_univ, hpart, Finset.card_biUnion hdisj]
    simp only [hfib, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  let validU : Finset (ZMod g.Q) := Finset.univ.filter fun u => g.validBin (g.binOf u)
  have hvalidU : validU.card = g.numValidBins * g.f := by
    rw [← g.card_validBins, ← Fintype.card_fin g.f, ← Finset.card_univ (α := Fin g.f),
      ← Finset.card_product]
    refine Finset.card_bij
      (fun u _ => (⟨g.binOf u, g.binOf_lt u⟩, ⟨u.val % g.f, Nat.mod_lt _ g.hf⟩)) ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter] at hu
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
      rw [validBins, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hu.2⟩
    · intro u₁ _ u₂ _ h
      have h1 : u₁.val / g.f = u₂.val / g.f := congrArg (fun x => x.1.val) h
      have h2 : u₁.val % g.f = u₂.val % g.f := congrArg (fun x => x.2.val) h
      apply ZMod.val_injective
      have e1 := Nat.div_add_mod u₁.val g.f
      have e2 := Nat.div_add_mod u₂.val g.f
      rw [h1, h2] at e1
      omega
    · intro kr hkr
      rcases kr with ⟨k, r⟩
      have hk : k ∈ g.validBins := (Finset.mem_product.mp hkr).1
      rw [validBins, Finset.mem_filter] at hk
      let n : ℕ := g.f * k.val + r.val
      have hn : n < g.Q := by
        dsimp [n, Q]
        have hk1 : k.val + 1 ≤ g.L := k.isLt
        nlinarith [r.isLt, Nat.mul_le_mul_right g.f hk1]
      have hdiv : n / g.f = k.val := by
        dsimp [n]
        rw [Nat.mul_add_div g.hf, Nat.div_eq_of_lt r.isLt, add_zero]
      have hmod : n % g.f = r.val := by
        dsimp [n]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      refine ⟨(n : ZMod g.Q), ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simpa [binOf, ZMod.val_natCast_of_lt hn, hdiv] using hk.2⟩
      · apply Prod.ext
        · exact Fin.ext (by simp [binOf, ZMod.val_natCast_of_lt hn, hdiv])
        · exact Fin.ext (by simp [ZMod.val_natCast_of_lt hn, hmod])
  have hblocks : (g.blocks p).card = validU.card * (fiber 0).card := by
    have hpart : g.blocks p = validU.biUnion fiber := by
      ext x
      rw [blocks, Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · intro hx
        refine ⟨g.subsetSum (g.S p) x, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · rintro ⟨u, hu, hxu⟩
        rw [Finset.mem_filter] at hu hxu
        exact ⟨Finset.mem_univ _, by simpa [isBlock, bin, hxu.2] using hu.2⟩
    have hdisj : Set.PairwiseDisjoint (validU : Set (ZMod g.Q)) fiber :=
      fun u _ v _ huv => hfib_disj u v huv
    rw [hpart, Finset.card_biUnion hdisj]
    simp only [hfib, Finset.sum_const, smul_eq_mul]
  set fc := (fiber 0).card
  rw [hblocks, hvalidU, hM]
  change g.numValidBins * g.f * fc * g.L = g.L * g.f * fc * g.numValidBins
  ring

theorem L_dvd_M (ht : 0 < g.t) : g.L ∣ g.M := by
  have hd : 0 < g.d := by
    have hne : (g.S ⟨0, ht⟩).Nonempty := Finset.card_pos.mp (by rw [g.hScard]; exact g.hf)
    exact Fin.pos hne.choose
  obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [M, hd', pow_succ, Q]
  exact ⟨g.f * (g.L * g.f) ^ d', by ring⟩

theorem card_blocks (p : Fin g.t) : (g.blocks p).card = g.numBlocks := by
  have hdvd := g.L_dvd_M (Fin.pos p)
  apply Nat.eq_of_mul_eq_mul_right g.L_pos
  rw [g.card_blocks_mul_L p, numBlocks, mul_right_comm, Nat.div_mul_cancel hdvd]

theorem card_blocks_ge (p : Fin g.t) :
    (1 - 4 / (g.b : ℝ)) * (g.M : ℝ) ≤ ((g.blocks p).card : ℝ) := by
  have hbR : (4 : ℝ) ≤ (g.b : ℝ) := by exact_mod_cast g.hb
  have hbpos : (0 : ℝ) < (g.b : ℝ) := by linarith
  have hLpos : (0 : ℝ) < (g.L : ℝ) := by exact_mod_cast g.L_pos
  have hLR : (g.L : ℝ) = (g.b : ℝ) ^ 2 := by rw [g.hL]; push_cast; ring
  have hKge : (g.L : ℝ) - 4 * (g.b : ℝ) ≤ (g.numValidBins : ℝ) := by
    have h4 := g.four_mul_b_le_L
    have hb := g.hb
    have hnat : g.L - 4 * g.b ≤ g.numValidBins := by dsimp [numValidBins]; omega
    have := Nat.cast_le (α := ℝ).mpr hnat
    rwa [Nat.cast_sub h4, Nat.cast_mul, Nat.cast_ofNat] at this
  have heq : ((g.blocks p).card : ℝ) * (g.L : ℝ) = (g.M : ℝ) * (g.numValidBins : ℝ) := by
    exact_mod_cast g.card_blocks_mul_L p
  have hmul : (1 - 4 / (g.b : ℝ)) * (g.M : ℝ) * (g.L : ℝ) ≤
      ((g.blocks p).card : ℝ) * (g.L : ℝ) := by
    rw [heq]
    have h1 : (1 - 4 / (g.b : ℝ)) * (g.L : ℝ) = (g.L : ℝ) - 4 * (g.b : ℝ) := by
      rw [hLR]; field_simp
    calc (1 - 4 / (g.b : ℝ)) * (g.M : ℝ) * (g.L : ℝ)
        = (g.M : ℝ) * ((1 - 4 / (g.b : ℝ)) * (g.L : ℝ)) := by ring
      _ = (g.M : ℝ) * ((g.L : ℝ) - 4 * (g.b : ℝ)) := by rw [h1]
      _ ≤ (g.M : ℝ) * (g.numValidBins : ℝ) :=
          mul_le_mul_of_nonneg_left hKge (Nat.cast_nonneg _)
  exact le_of_mul_le_mul_right hmul hLpos

theorem numBlocks_pos (ht : 0 < g.t) : 0 < g.numBlocks := by
  have hdvd := g.L_dvd_M ht
  have hq : 0 < g.M / g.L := Nat.div_pos (Nat.le_of_dvd g.M_pos hdvd) g.L_pos
  have hk : 0 < g.numValidBins := by
    dsimp [numValidBins]; have := g.hb; have := g.four_mul_b_le_L; omega
  exact Nat.mul_pos hq hk

/-! ### Guard addresses and block geometry -/

/-- Guard point `y_c = x - (k - 2(c + 1)) • 1_{S p}` (using 0-indexed `c : Fin b`). -/
def guardPt (p : Fin g.t) (x : g.Pt) (c : Fin g.b) : g.Pt :=
  let shift : ℕ := g.bin p x - 2 * (c.val + 1)
  fun r => x r - (shift : ZMod g.Q) * g.indVec (g.S p) r

/-- Guard address `(c, y_c, k)`. -/
abbrev GuardAddr := Fin g.b × g.Pt × Fin g.L

def guardAddr (p : Fin g.t) (x : g.Pt) (c : Fin g.b) : g.GuardAddr :=
  (c, g.guardPt p x c, g.binFin p x)

theorem subsetSum_indVec (A B : Finset (Fin g.d)) :
    g.subsetSum B (g.indVec A) = ((A ∩ B).card : ZMod g.Q) := by
  unfold subsetSum indVec
  rw [Finset.sum_boole]
  congr 1
  apply congrArg Finset.card
  ext r
  simp [and_comm]

theorem subsetSum_indVec_self (A : Finset (Fin g.d)) :
    g.subsetSum A (g.indVec A) = (A.card : ZMod g.Q) := by
  rw [g.subsetSum_indVec, Finset.inter_self]

/-- The `S q`-sum shift from `x` to `guardPt p x c`. -/
theorem subsetSum_guardPt (p q : Fin g.t) (x : g.Pt) (c : Fin g.b) :
    g.subsetSum (g.S q) (g.guardPt p x c) =
      g.subsetSum (g.S q) x -
        ((g.bin p x - 2 * (c.val + 1) : ℕ) : ZMod g.Q) * ((g.S p ∩ g.S q).card : ZMod g.Q) := by
  unfold subsetSum guardPt
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [show ∑ r ∈ g.S q, g.indVec (g.S p) r = g.subsetSum (g.S q) (g.indVec (g.S p)) from rfl,
    g.subsetSum_indVec]

/-- In its own placement `p`, `guardPt p x c` lands strictly in bin `2 * (c + 1)`. -/
theorem bin_guardPt (p : Fin g.t) (x : g.Pt) (hx : g.isBlock p x) (c : Fin g.b) :
    g.bin p (g.guardPt p x c) = 2 * (c.val + 1) := by
  unfold bin
  rw [g.subsetSum_guardPt, Finset.inter_self, g.hScard p]
  set s := g.subsetSum (g.S p) x
  set k := s.val / g.f
  set rem := s.val % g.f
  have hk_eq : g.bin p x = k := rfl
  rw [hk_eq]
  have h2c : 2 * (c.val + 1) ≤ k := by
    have := hx.1; have := c.isLt; omega
  have hrem_lt : rem < g.f := Nat.mod_lt _ g.hf
  have hdiv : g.f * k + rem = s.val := Nat.div_add_mod s.val g.f
  have htarget_lt : g.f * (2 * (c.val + 1)) + rem < g.Q := by
    have hQ : g.Q = g.L * g.f := rfl
    have hle : 2 * (c.val + 1) + 1 ≤ g.L := by
      have := c.isLt; have := g.hb; have := g.four_mul_b_le_L; omega
    nlinarith [Nat.mul_le_mul_right g.f hle]
  have hcast : s - ((k - 2 * (c.val + 1) : ℕ) : ZMod g.Q) * (g.f : ZMod g.Q) =
      ((g.f * (2 * (c.val + 1)) + rem : ℕ) : ZMod g.Q) := by
    apply sub_eq_iff_eq_add.mpr
    have hnat : s.val = g.f * (2 * (c.val + 1)) + rem + (k - 2 * (c.val + 1)) * g.f := by
      have hsub : (k - 2 * (c.val + 1)) * g.f + 2 * (c.val + 1) * g.f = k * g.f := by
        rw [← Nat.add_mul, Nat.sub_add_cancel h2c]
      nlinarith
    conv_lhs => rw [← ZMod.natCast_zmod_val s]
    rw [← Nat.cast_mul, ← Nat.cast_add]
    exact congrArg (Nat.cast (R := ZMod g.Q)) hnat
  rw [hcast, binOf, ZMod.val_natCast_of_lt htarget_lt,
    Nat.mul_add_div g.hf, Nat.div_eq_of_lt hrem_lt, add_zero]

/-- Within a single placement `p`, distinct blocks use disjoint guard addresses. -/
theorem guardAddr_inj {p : Fin g.t} {x x' : g.Pt} {c c' : Fin g.b}
    (heq : g.guardAddr p x c = g.guardAddr p x' c') : c = c' ∧ x = x' := by
  have hc : c = c' := congrArg Prod.fst heq
  subst hc
  have hk : g.bin p x = g.bin p x' := congrArg (fun a => a.2.2.val) heq
  have hy : g.guardPt p x c = g.guardPt p x' c := congrArg (fun a => a.2.1) heq
  refine ⟨rfl, ?_⟩
  funext r
  have hr := congrFun hy r
  simp only [guardPt, hk] at hr
  exact sub_left_injective hr

/-- A guard address occurs in placement `q` if it equals `guardAddr q x c` for some block `x`. -/
def guardInPlacement (q : Fin g.t) (a : g.GuardAddr) : Prop :=
  ∃ x : g.Pt, g.isBlock q x ∧ g.guardAddr q x a.1 = a

/-- If a guard address `(c, y, k)` belongs to placement `q`, then `bin q y = 2 * (c + 1)`. -/
theorem bin_of_guardInPlacement {q : Fin g.t} {a : g.GuardAddr}
    (ha : g.guardInPlacement q a) : g.bin q a.2.1 = 2 * (a.1.val + 1) := by
  obtain ⟨x, hx, hax⟩ := ha
  have hy : g.guardPt q x a.1 = a.2.1 := congrArg (fun z => z.2.1) hax
  rw [← hy]
  exact g.bin_guardPt q x hx a.1

/-! ### Circular bin separation -/

/-- Two bins in `{0, ..., L - 1}` have at least one intervening bin in both cyclic directions. -/
def binsSeparated (k₁ k₂ : ℕ) : Prop :=
  k₁ < g.L ∧ k₂ < g.L ∧
    ((k₁ + 2 ≤ k₂ ∧ k₂ + 2 ≤ k₁ + g.L) ∨ (k₂ + 2 ≤ k₁ ∧ k₁ + 2 ≤ k₂ + g.L))

theorem binsSeparated_symm {k₁ k₂ : ℕ} (h : g.binsSeparated k₁ k₂) :
    g.binsSeparated k₂ k₁ :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

theorem binsSeparated_guard_guard {c₁ c₂ : Fin g.b} (hne : c₁ ≠ c₂) :
    g.binsSeparated (2 * (c₁.val + 1)) (2 * (c₂.val + 1)) := by
  have hb := g.hb; have hL4 := g.four_mul_b_le_L
  have h1 := c₁.isLt; have h2 := c₂.isLt
  have hv : c₁.val ≠ c₂.val := fun h => hne (Fin.ext h)
  refine ⟨by omega, by omega, ?_⟩
  omega

theorem binsSeparated_guard_valid (c : Fin g.b) {k : ℕ} (hk : g.validBin k) :
    g.binsSeparated (2 * (c.val + 1)) k := by
  have h1 := c.isLt
  have h2 := g.validBin_lt k hk
  rcases hk with ⟨_, _⟩
  exact ⟨by omega, h2, Or.inl ⟨by omega, by omega⟩⟩

private theorem val_sub_eq_ite (a b : ZMod g.Q) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else g.Q + a.val - b.val := by
  split_ifs with hba
  · have heq : a - b = ((a.val - b.val : ℕ) : ZMod g.Q) := by
      rw [Nat.cast_sub hba, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [heq, ZMod.val_natCast_of_lt (by have := a.val_lt; omega)]
  · have heq : a - b = ((g.Q + a.val - b.val : ℕ) : ZMod g.Q) := by
      have hle : b.val ≤ g.Q + a.val := by have := b.val_lt; omega
      rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, zero_add,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [heq, ZMod.val_natCast_of_lt (by have := a.val_lt; omega)]

private theorem val_sub_gt_f_of_binsSeparated {u v : ZMod g.Q}
    (hsep : g.binsSeparated (g.binOf u) (g.binOf v)) :
    g.f < (u - v).val ∧ g.f < (v - u).val := by
  rcases hsep with ⟨_, _, hcase⟩
  have hf := g.hf
  have hQ : g.Q = g.L * g.f := rfl
  have hu_lo : g.binOf u * g.f ≤ u.val := by
    rw [mul_comm]; exact Nat.mul_div_le u.val g.f
  have hu_hi : u.val < (g.binOf u + 1) * g.f := by
    rw [mul_comm]; exact Nat.lt_mul_div_succ u.val hf
  have hv_lo : g.binOf v * g.f ≤ v.val := by
    rw [mul_comm]; exact Nat.mul_div_le v.val g.f
  have hv_hi : v.val < (g.binOf v + 1) * g.f := by
    rw [mul_comm]; exact Nat.lt_mul_div_succ v.val hf
  rw [g.val_sub_eq_ite u v, g.val_sub_eq_ite v u]
  rcases hcase with ⟨hgap1, hgap2⟩ | ⟨hgap1, hgap2⟩
  · have h1 : u.val + g.f < v.val := by nlinarith
    have h2 : v.val + g.f < g.Q + u.val := by nlinarith
    have hvu : u.val < v.val := by omega
    have hnot : ¬ v.val ≤ u.val := by omega
    simp only [hnot, hvu.le, ↓reduceIte]
    omega
  · have h1 : v.val + g.f < u.val := by nlinarith
    have h2 : u.val + g.f < g.Q + v.val := by nlinarith
    have huv : v.val < u.val := by omega
    have hnot : ¬ u.val ≤ v.val := by omega
    simp only [hnot, huv.le, ↓reduceIte]
    omega

/-- Two elements of `ZMod Q` in separated bins cannot differ by an integer of magnitude `< f`. -/
theorem not_sub_eq_intCast_of_binsSeparated {u v : ZMod g.Q} {δ : ℤ}
    (hsep : g.binsSeparated (g.binOf u) (g.binOf v))
    (hδ : δ.natAbs < g.f) (heq : u - v = (δ : ZMod g.Q)) : False := by
  have ⟨h1, h2⟩ := g.val_sub_gt_f_of_binsSeparated hsep
  have hfQ : g.f ≤ g.Q := Nat.le_mul_of_pos_left g.f g.L_pos
  rcases Int.natAbs_eq δ with hpos | hneg
  · have hcast : (δ : ZMod g.Q) = (δ.natAbs : ZMod g.Q) := by
      have := congrArg (Int.cast (R := ZMod g.Q)) hpos
      simpa using this
    rw [heq, hcast, ZMod.val_natCast_of_lt (lt_of_lt_of_le hδ hfQ)] at h1
    omega
  · have hcast : -(δ : ZMod g.Q) = (δ.natAbs : ZMod g.Q) := by
      have := congrArg (Int.cast (R := ZMod g.Q)) hneg
      simp only [Int.cast_neg, Int.cast_natCast] at this
      rw [this, neg_neg]
    have hvu : v - u = (δ.natAbs : ZMod g.Q) := by
      calc v - u = -(u - v) := by ring
        _ = -(δ : ZMod g.Q) := by rw [heq]
        _ = (δ.natAbs : ZMod g.Q) := hcast
    rw [hvu, ZMod.val_natCast_of_lt (lt_of_lt_of_le hδ hfQ)] at h2
    omega

/-- Guard-minus-leaf shift along another placement `q ≠ p` has integer magnitude `< f / 4`. -/
theorem subsetSum_guardPt_sub_leaf_int {p q : Fin g.t} (hpq : p ≠ q) (x : g.Pt) (c : Fin g.b) :
    ∃ δ : ℤ, 4 * δ.natAbs < g.f ∧
      g.subsetSum (g.S q) (g.guardPt p x c) - g.subsetSum (g.S q) x = (δ : ZMod g.Q) := by
  let shift : ℕ := g.bin p x - 2 * (c.val + 1)
  refine ⟨-((shift * (g.S p ∩ g.S q).card : ℕ) : ℤ), ?_, ?_⟩
  · simp only [Int.natAbs_neg, Int.natAbs_natCast]
    have hshift : shift ≤ g.L := by
      have := g.bin_lt p x; dsimp [shift]; omega
    have h1 : 4 * (shift * (g.S p ∩ g.S q).card) ≤ 4 * g.L * (g.S p ∩ g.S q).card := by
      have := Nat.mul_le_mul_right (g.S p ∩ g.S q).card hshift
      linarith
    exact lt_of_le_of_lt h1 (g.hSinter p q hpq)
  · rw [g.subsetSum_guardPt]
    push_cast
    ring

/-- No guard of placement `p` at `x` can belong to `q ≠ p` when `x` is a block of `q`. -/
theorem not_block_and_guard_other {p q : Fin g.t} (hpq : p ≠ q) {x : g.Pt} {c : Fin g.b}
    (hxq : g.isBlock q x) (hgq : g.guardInPlacement q (g.guardAddr p x c)) : False := by
  obtain ⟨δ, hδ, heq⟩ := g.subsetSum_guardPt_sub_leaf_int hpq x c
  have hbg : g.binOf (g.subsetSum (g.S q) (g.guardPt p x c)) = 2 * (c.val + 1) :=
    g.bin_of_guardInPlacement hgq
  have hsep : g.binsSeparated (g.binOf (g.subsetSum (g.S q) (g.guardPt p x c)))
      (g.binOf (g.subsetSum (g.S q) x)) := by
    rw [hbg]
    exact g.binsSeparated_guard_valid c hxq
  exact g.not_sub_eq_intCast_of_binsSeparated hsep (by omega) heq

/-- Two guards of distinct colors shifted from `x` cannot both occur in a placement `q`
    distinct from both `p₁` and `p₂`. -/
theorem not_two_guards_other {p₁ p₂ q : Fin g.t} (h1 : p₁ ≠ q) (h2 : p₂ ≠ q)
    {x : g.Pt} {c₁ c₂ : Fin g.b} (hc : c₁ ≠ c₂)
    (hg1 : g.guardInPlacement q (g.guardAddr p₁ x c₁))
    (hg2 : g.guardInPlacement q (g.guardAddr p₂ x c₂)) : False := by
  obtain ⟨δ₁, hδ₁, heq₁⟩ := g.subsetSum_guardPt_sub_leaf_int h1 x c₁
  obtain ⟨δ₂, hδ₂, heq₂⟩ := g.subsetSum_guardPt_sub_leaf_int h2 x c₂
  have hdiff : g.subsetSum (g.S q) (g.guardPt p₁ x c₁) -
      g.subsetSum (g.S q) (g.guardPt p₂ x c₂) = ((δ₁ - δ₂ : ℤ) : ZMod g.Q) := by
    rw [Int.cast_sub, ← heq₁, ← heq₂]; ring
  have habs : (δ₁ - δ₂).natAbs < g.f := by
    have htri := Int.natAbs_sub_le δ₁ δ₂
    omega
  have hb1 : g.binOf (g.subsetSum (g.S q) (g.guardPt p₁ x c₁)) = 2 * (c₁.val + 1) :=
    g.bin_of_guardInPlacement hg1
  have hb2 : g.binOf (g.subsetSum (g.S q) (g.guardPt p₂ x c₂)) = 2 * (c₂.val + 1) :=
    g.bin_of_guardInPlacement hg2
  have hsep : g.binsSeparated (g.binOf (g.subsetSum (g.S q) (g.guardPt p₁ x c₁)))
      (g.binOf (g.subsetSum (g.S q) (g.guardPt p₂ x c₂))) := by
    rw [hb1, hb2]
    exact g.binsSeparated_guard_guard hc
  exact g.not_sub_eq_intCast_of_binsSeparated hsep habs hdiff

/-! ### Physical grid vertices, block embeddings, and First Separation -/

/-- Local block vertices: `b` equal leaf color classes of size `lc`, and `b` guard classes
    of sizes `gc c`. -/
abbrev LocalVertex (b lc : ℕ) (gc : Fin b → ℕ) :=
  (Fin b × Fin lc) ⊕ (Σ c : Fin b, Fin (gc c))

/-- Color of a local vertex (both leaves and guards carry a color in `Fin b`). -/
def LocalVertex.color {b lc : ℕ} {gc : Fin b → ℕ} : LocalVertex b lc gc → Fin b
  | Sum.inl (c, _) => c
  | Sum.inr ⟨c, _⟩ => c

/-- A local graph is valid for the grid if leaves are independent, each guard color class
    is independent, and leaf-guard edges only join equal colors. -/
def ValidLocalGraph {b lc : ℕ} {gc : Fin b → ℕ} (H : SimpleGraph (LocalVertex b lc gc)) : Prop :=
  (∀ c₁ i₁ c₂ i₂, ¬ H.Adj (Sum.inl (c₁, i₁)) (Sum.inl (c₂, i₂))) ∧
  (∀ c i₁ i₂, ¬ H.Adj (Sum.inr ⟨c, i₁⟩) (Sum.inr ⟨c, i₂⟩)) ∧
  (∀ c₁ i₁ c₂ i₂, H.Adj (Sum.inl (c₁, i₁)) (Sum.inr ⟨c₂, i₂⟩) → c₁ = c₂)

/-- Per-class permutations used to embed a local graph into one grid block. -/
structure BlockPerm (b lc : ℕ) (gc : Fin b → ℕ) where
  leaf : Fin b → Equiv.Perm (Fin lc)
  guard : (c : Fin b) → Equiv.Perm (Fin (gc c))

/-- Physical vertices of the grid: `lc` leaves per `(x, c)` and `gc c` guards per `(c, y, k)`. -/
inductive GridVertex (lc : ℕ) (gc : Fin g.b → ℕ) where
  | leaf (x : g.Pt) (c : Fin g.b) (idx : Fin lc)
  | guard (c : Fin g.b) (y : g.Pt) (k : Fin g.L) (idx : Fin (gc c))
  deriving DecidableEq

/-- Equivalence exposing the `Fintype` structure and cardinality of `GridVertex`. -/
def gridVertexEquiv (lc : ℕ) (gc : Fin g.b → ℕ) :
    g.GridVertex lc gc ≃
      (g.Pt × Fin g.b × Fin lc) ⊕ (Σ c : Fin g.b, g.Pt × Fin g.L × Fin (gc c)) where
  toFun
    | .leaf x c idx => Sum.inl (x, c, idx)
    | .guard c y k idx => Sum.inr ⟨c, y, k, idx⟩
  invFun
    | Sum.inl (x, c, idx) => .leaf x c idx
    | Sum.inr ⟨c, y, k, idx⟩ => .guard c y k idx
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with ⟨x, c, idx⟩ | ⟨c, y, k, idx⟩ <;> rfl

instance instFintypeGridVertex (lc : ℕ) (gc : Fin g.b → ℕ) : Fintype (g.GridVertex lc gc) :=
  Fintype.ofEquiv _ (g.gridVertexEquiv lc gc).symm

theorem card_gridVertex (lc : ℕ) (gc : Fin g.b → ℕ) :
    Fintype.card (g.GridVertex lc gc) =
      g.M * (g.b * lc + g.L * ∑ c : Fin g.b, gc c) := by
  rw [Fintype.card_congr (g.gridVertexEquiv lc gc), Fintype.card_sum,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin, g.card_Pt]
  rw [show (∑ c : Fin g.b, g.M * (g.L * gc c)) = g.M * (g.L * ∑ c : Fin g.b, gc c) by
    rw [Finset.mul_sum, Finset.mul_sum]]
  ring

/-- Embed a local vertex into block `(p, x)` using per-class permutation `π`. -/
def blockEmbed {lc : ℕ} {gc : Fin g.b → ℕ} (p : Fin g.t) (x : g.Pt)
    (π : BlockPerm g.b lc gc) : LocalVertex g.b lc gc → g.GridVertex lc gc
  | Sum.inl (c, idx) => .leaf x c (π.leaf c idx)
  | Sum.inr ⟨c, idx⟩ => .guard c (g.guardPt p x c) (g.binFin p x) (π.guard c idx)

theorem blockEmbed_injective {lc : ℕ} {gc : Fin g.b → ℕ} (p : Fin g.t) (x : g.Pt)
    (π : BlockPerm g.b lc gc) : Function.Injective (g.blockEmbed p x π) := by
  rintro (⟨c₁, i₁⟩ | ⟨c₁, i₁⟩) (⟨c₂, i₂⟩ | ⟨c₂, i₂⟩) h
  · simp only [blockEmbed, GridVertex.leaf.injEq] at h
    rcases h with ⟨_, rfl, hi⟩
    simp [(π.leaf c₁).injective hi]
  · cases h
  · cases h
  · simp only [blockEmbed, GridVertex.guard.injEq] at h
    rcases h with ⟨rfl, _, _, hi⟩
    have hi' : π.guard c₁ i₁ = π.guard c₁ i₂ := eq_of_heq hi
    simp [(π.guard c₁).injective hi']

/-- Whether a physical vertex belongs to the block `(p, x)`. -/
def inBlock {lc : ℕ} {gc : Fin g.b → ℕ} (p : Fin g.t) (x : g.Pt) : g.GridVertex lc gc → Prop
  | .leaf x' _ _ => g.isBlock p x ∧ x' = x
  | .guard c y k _ => g.isBlock p x ∧ g.guardAddr p x c = (c, y, k)

/-- Whether a physical vertex belongs to some block of placement `p`. -/
def inPlacement {lc : ℕ} {gc : Fin g.b → ℕ} (p : Fin g.t) : g.GridVertex lc gc → Prop
  | .leaf x _ _ => g.isBlock p x
  | .guard c y k _ => g.guardInPlacement p (c, y, k)

theorem inPlacement_iff_exists_inBlock {lc : ℕ} {gc : Fin g.b → ℕ}
    (p : Fin g.t) (v : g.GridVertex lc gc) :
    g.inPlacement p v ↔ ∃ x : g.Pt, g.inBlock p x v := by
  cases v with
  | leaf x c idx => simp [inPlacement, inBlock]
  | guard c y k idx => simp [inPlacement, inBlock, guardInPlacement]

theorem inBlock_unique {lc : ℕ} {gc : Fin g.b → ℕ} {p : Fin g.t} {x x' : g.Pt}
    {v : g.GridVertex lc gc} (h : g.inBlock p x v) (h' : g.inBlock p x' v) : x = x' := by
  cases v with
  | leaf y c idx => exact h.2.symm.trans h'.2
  | guard c y k idx => exact (g.guardAddr_inj (h.2.trans h'.2.symm)).2

theorem blockEmbed_inBlock {lc : ℕ} {gc : Fin g.b → ℕ} {p : Fin g.t} {x : g.Pt}
    (hx : g.isBlock p x) (π : BlockPerm g.b lc gc) (w : LocalVertex g.b lc gc) :
    g.inBlock p x (g.blockEmbed p x π w) := by
  rcases w with ⟨c, i⟩ | ⟨c, i⟩
  · exact ⟨hx, rfl⟩
  · exact ⟨hx, rfl⟩

/-- Every vertex in block `(p, x)` is the image under `blockEmbed p x π` of a local vertex. -/
theorem exists_preimage_inBlock {lc : ℕ} {gc : Fin g.b → ℕ} {p : Fin g.t} {x : g.Pt}
    (π : BlockPerm g.b lc gc) {v : g.GridVertex lc gc} (hv : g.inBlock p x v) :
    ∃ w : LocalVertex g.b lc gc, g.blockEmbed p x π w = v := by
  cases v with
  | leaf x' c idx =>
    rcases hv with ⟨_, rfl⟩
    exact ⟨Sum.inl (c, (π.leaf c).symm idx), by simp [blockEmbed]⟩
  | guard c y k idx =>
    rcases hv with ⟨_, haddr⟩
    have hy : g.guardPt p x c = y := congrArg (fun a => a.2.1) haddr
    have hk : g.binFin p x = k := congrArg (fun a => a.2.2) haddr
    exact ⟨Sum.inr ⟨c, (π.guard c).symm idx⟩, by simp [blockEmbed, hy, hk]⟩

/-- Base adjacency from a single placement `p` at block `x`. -/
def blockAdj {lc : ℕ} {gc : Fin g.b → ℕ} (H : SimpleGraph (LocalVertex g.b lc gc))
    (π : BlockPerm g.b lc gc) (p : Fin g.t) (x : g.Pt) (u v : g.GridVertex lc gc) : Prop :=
  g.isBlock p x ∧ ∃ w₁ w₂ : LocalVertex g.b lc gc,
    H.Adj w₁ w₂ ∧ g.blockEmbed p x π w₁ = u ∧ g.blockEmbed p x π w₂ = v

/-- Union of all placement block graphs (before adding second-separation edges). -/
def baseGraph {lc : ℕ} {gc : Fin g.b → ℕ} (H : SimpleGraph (LocalVertex g.b lc gc))
    (π : Fin g.t → g.Pt → BlockPerm g.b lc gc) : SimpleGraph (g.GridVertex lc gc) where
  Adj u v := ∃ p : Fin g.t, ∃ x : g.Pt, g.blockAdj H (π p x) p x u v
  symm := ⟨by
    rintro u v ⟨p, x, hx, w₁, w₂, hadj, rfl, rfl⟩
    exact ⟨p, x, hx, w₂, w₁, hadj.symm, rfl, rfl⟩⟩
  loopless := ⟨by
    rintro u ⟨p, x, _, w₁, w₂, hadj, hu1, hu2⟩
    have : w₁ = w₂ := g.blockEmbed_injective p x (π p x) (hu1.trans hu2.symm)
    subst this
    exact H.loopless.irrefl w₁ hadj⟩

/-- **G02 (First Separation):** Restricting `baseGraph` to placement `q` yields exactly
    the disjoint union of its embedded blocks, with no cross-block edges and no edges
    leaking from other placements `p ≠ q`. -/
theorem first_separation {lc : ℕ} {gc : Fin g.b → ℕ}
    {H : SimpleGraph (LocalVertex g.b lc gc)} (hH : ValidLocalGraph H)
    (π : Fin g.t → g.Pt → BlockPerm g.b lc gc)
    {q : Fin g.t} {x₁ x₂ : g.Pt} (hx₁ : g.isBlock q x₁) (hx₂ : g.isBlock q x₂)
    (w₁ w₂ : LocalVertex g.b lc gc) :
    (g.baseGraph H π).Adj (g.blockEmbed q x₁ (π q x₁) w₁) (g.blockEmbed q x₂ (π q x₂) w₂) ↔
      x₁ = x₂ ∧ H.Adj w₁ w₂ := by
  constructor
  · rintro ⟨p, x, hxp, a₁, a₂, hadj, he₁, he₂⟩
    have hin₁ : g.inPlacement q (g.blockEmbed p x (π p x) a₁) := by
      rw [he₁]; exact (g.inPlacement_iff_exists_inBlock q _).mpr ⟨x₁, g.blockEmbed_inBlock hx₁ _ _⟩
    have hin₂ : g.inPlacement q (g.blockEmbed p x (π p x) a₂) := by
      rw [he₂]; exact (g.inPlacement_iff_exists_inBlock q _).mpr ⟨x₂, g.blockEmbed_inBlock hx₂ _ _⟩
    have hpq : p = q := by
      by_contra hne
      rcases a₁ with ⟨c₁, i₁⟩ | ⟨c₁, i₁⟩ <;> rcases a₂ with ⟨c₂, i₂⟩ | ⟨c₂, i₂⟩
      · exact hH.1 c₁ i₁ c₂ i₂ hadj
      · exact g.not_block_and_guard_other hne hin₁ hin₂
      · exact g.not_block_and_guard_other hne hin₂ hin₁
      · have hc : c₁ ≠ c₂ := fun h => by subst h; exact hH.2.1 c₁ i₁ i₂ hadj
        exact g.not_two_guards_other hne hne hc hin₁ hin₂
    subst hpq
    have hb₁ : g.inBlock p x (g.blockEmbed p x₁ (π p x₁) w₁) := by
      rw [← he₁]; exact g.blockEmbed_inBlock hxp _ _
    have hb₂ : g.inBlock p x (g.blockEmbed p x₂ (π p x₂) w₂) := by
      rw [← he₂]; exact g.blockEmbed_inBlock hxp _ _
    have ex₁ : x = x₁ := g.inBlock_unique hb₁ (g.blockEmbed_inBlock hx₁ _ _)
    have ex₂ : x = x₂ := g.inBlock_unique hb₂ (g.blockEmbed_inBlock hx₂ _ _)
    subst ex₁; subst ex₂
    have ew₁ : a₁ = w₁ := g.blockEmbed_injective p x (π p x) he₁
    have ew₂ : a₂ = w₂ := g.blockEmbed_injective p x (π p x) he₂
    subst ew₁; subst ew₂
    exact ⟨rfl, hadj⟩
  · rintro ⟨rfl, hadj⟩
    exact ⟨q, x₁, hx₁, w₁, w₂, hadj, rfl, rfl⟩

/-- Construct `GridParams` from `G01_sparse_placements`. -/
theorem exists_of_G01 :
    ∀ᶠ b : ℕ in atTop, ∀ᶠ z : ℝ in atTop,
      ∃ g : GridParams,
        g.b = b ∧ g.L = b ^ 2 ∧
        g.f = ⌈(b : ℝ) ^ 4 * z ^ 2⌉₊ ∧
        g.d = g.L ^ 2 * g.f ∧
        g.t = ⌈Real.exp (z ^ 2)⌉₊ ∧
        0 < g.t := by
  filter_upwards [G01_sparse_placements, eventually_ge_atTop (4 : ℕ)] with b hG01 hb
  filter_upwards [hG01, eventually_ge_atTop (1 : ℝ)] with z hz hz1
  obtain ⟨S, hScard, hSinter⟩ := hz
  have hbR : (4 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hf : 0 < ⌈(b : ℝ) ^ 4 * z ^ 2⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have ht : 0 < ⌈Real.exp (z ^ 2)⌉₊ := Nat.ceil_pos.mpr (Real.exp_pos _)
  have hLposR : (0 : ℝ) < 4 * ((b ^ 2 : ℕ) : ℝ) := by
    have : 0 < b ^ 2 := by positivity
    positivity
  refine ⟨⟨b, b ^ 2, ⌈(b : ℝ) ^ 4 * z ^ 2⌉₊, (b ^ 2) ^ 2 * ⌈(b : ℝ) ^ 4 * z ^ 2⌉₊,
      ⌈Real.exp (z ^ 2)⌉₊, S, hb, rfl, hf, hScard, fun p q hpq => ?_⟩,
    rfl, rfl, rfl, rfl, rfl, ht⟩
  have hR := (lt_div_iff₀ hLposR).mp (hSinter p q hpq)
  have hR' : ((4 * b ^ 2 * (S p ∩ S q).card : ℕ) : ℝ) < (⌈(b : ℝ) ^ 4 * z ^ 2⌉₊ : ℝ) := by
    push_cast at hR ⊢
    linarith
  exact_mod_cast hR'

end GridParams

end JSP496
