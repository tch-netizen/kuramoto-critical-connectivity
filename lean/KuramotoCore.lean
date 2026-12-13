import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.LocalExtr

/-!
# Finite-graph Kuramoto foundation

Graphs are undirected and have no loops. The energy sums each undirected edge
once, by selecting its unique endpoint order in `Fin n`. Local minima are
ordinary (not strict) local minima on the finite product of real phase lines.
Synchrony is equality modulo `2*pi`, not equality of the chosen real lifts.
Both main propositions range over finite sizes at least two; this is
the range in which minimum degree divided by `n-1` has its usual meaning.
These propositions are statements only, not assertions that they hold.
-/

namespace KuramotoCore

abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
abbrev Phase (n : ℕ) := Fin n → ℝ

noncomputable def minimumDegree {n : ℕ} (G : Graph n) : ℕ := by
  classical
  exact G.minDegree

/-- Relative minimum degree, with denominator `n-1`. Main targets require `2 ≤ n`. -/
noncomputable def connectivity {n : ℕ} (G : Graph n) : ℝ :=
  (minimumDegree G : ℝ) / ((n - 1 : ℕ) : ℝ)

/-- The physical energy: one contribution `1-cos(theta_i-theta_j)` per edge. -/
noncomputable def energy {n : ℕ} (G : Graph n) (θ : Phase n) : ℝ := by
  classical
  exact ∑ i : Fin n, ∑ j : Fin n,
    if i < j ∧ G.Adj i j then 1 - Real.cos (θ i - θ j) else 0

/-- Local minimum in the usual finite-product topology, including degenerate minima. -/
def IsLocalMinimum {n : ℕ} (G : Graph n) (θ : Phase n) : Prop :=
  IsLocalMin (energy G) θ

/-- All phase differences are integer multiples of `2*pi`. -/
def Synchronous {n : ℕ} (θ : Phase n) : Prop :=
  ∀ i j : Fin n, ∃ k : ℤ, θ i - θ j = (2 * Real.pi) * (k : ℝ)

/-- The universal upper-bound target at threshold `tau`. No proof is asserted. -/
def UniversalSynchronization (τ : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ G : Graph n, τ ≤ connectivity G →
    ∀ θ : Phase n, IsLocalMinimum G θ → Synchronous θ

/-- The existential lower-bound target at threshold `tau`. No proof is asserted. -/
def NonsynchronousLocalMinimumExists (τ : ℝ) : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ ∃ G : Graph n, τ ≤ connectivity G ∧
    ∃ θ : Phase n, IsLocalMinimum G θ ∧ ¬ Synchronous θ

end KuramotoCore
