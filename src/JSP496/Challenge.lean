module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Erdős Problem #611 (JSP-000496) — Palomar Challenge Statement

Self-contained Challenge module importing only Mathlib.
Definitions reproduce `SimpleGraph.cliqueSizes`, `SimpleGraph.IsBigMaximalClique`,
`SimpleGraph.IsCliqueTransversal`, `SimpleGraph.cliqueTransversalNumber` (from
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Clique`) and
`AllMaximalCliquesAtLeast`, `cliqueThreshold`, `OriginalPartI`, `PartIAnswer`,
`PartIIAnswer`, `PartIITarget`, `StrongPartITarget` (from
`FormalConjectures/ErdosProblems/611.lean`).
-/

@[expose] public section

open Filter
open scoped Asymptotics

namespace SimpleGraph

/-- The set of sizes of the maximal cliques of `G`. -/
def cliqueSizes {V : Type} (G : SimpleGraph V) : Set ℕ :=
  { k | ∃ S : Finset V, Maximal (fun T : Finset V => G.IsClique (T : Set V)) S ∧ S.card = k }

/-- `s` is a maximal clique of `G` with at least two vertices. -/
def IsBigMaximalClique {V : Type*} (G : SimpleGraph V) (s : Finset V) : Prop :=
  Maximal (fun t : Finset V ↦ G.IsClique (t : Set V)) s ∧ 2 ≤ s.card

/-- `T` meets every maximal clique of `G` with at least two vertices. -/
def IsCliqueTransversal {V : Type*} (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ s, G.IsBigMaximalClique s → ∃ v ∈ s, v ∈ T

/-- The clique transversal number `τ(G)`: the minimal number of vertices that meet every
maximal clique of `G` with at least two vertices. -/
noncomputable def cliqueTransversalNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ T : Finset V, G.IsCliqueTransversal T ∧ T.card = k}

end SimpleGraph

namespace JSP496

/-- Every maximal clique of `G` has size at least `k`. -/
def AllMaximalCliquesAtLeast {V : Type} (G : SimpleGraph V) (k : ℝ) : Prop :=
  ∀ s ∈ G.cliqueSizes, k ≤ (s : ℝ)

/-- Minimum maximal-clique size threshold forcing `τ(G) < (1 - c) * n`. -/
noncomputable def cliqueThreshold (c : ℝ) (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∀ G : SimpleGraph (Fin n), AllMaximalCliquesAtLeast G (k : ℝ) →
    (G.cliqueTransversalNumber : ℝ) < (1 - c) * (n : ℝ)}

/-- Original Part I universal sublinear conjecture (false). -/
def OriginalPartI : Prop :=
  ∀ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    AllMaximalCliquesAtLeast G (c * (n : ℝ)) →
      (G.cliqueTransversalNumber : ℝ) ≤ ε * (n : ℝ)

/-- Negation of `OriginalPartI`. -/
def PartIAnswer : Prop := ¬ OriginalPartI

/-- Linear growth benchmark function for Part II. -/
def PartIIAnswer (_ : ℝ) (n : ℕ) : ℝ := (n : ℝ)

/-- Part II target: `cliqueThreshold c n = Θ(n)` for every `0 < c < 1`. -/
def PartIITarget : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 →
    (fun n ↦ (cliqueThreshold c n : ℝ)) =Θ[atTop] PartIIAnswer c

/-- Strong Part I counterexample: linear lower bound `δ * n ≤ τ(G)` for every `0 < c < 1`. -/
def StrongPartITarget : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      AllMaximalCliquesAtLeast G (c * (n : ℝ)) ∧
      δ * (n : ℝ) ≤ (G.cliqueTransversalNumber : ℝ)

theorem R01_neg : PartIAnswer := by sorry

theorem R01_strong : StrongPartITarget := by sorry

theorem R02_theta : PartIITarget := by sorry

theorem erdos_611_all_targets : PartIAnswer ∧ StrongPartITarget ∧ PartIITarget := by sorry

end JSP496
