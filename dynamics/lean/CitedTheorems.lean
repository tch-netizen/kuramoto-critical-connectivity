import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! External analytic input, stated solely for Euclidean gradient systems.
Each definition is a proposition. This module proves or postulates neither.
The exponents and constants in the first statement are local to each point.
-/
open Set Filter Topology
namespace Dynamics.Cited

/-- Łojasiewicz's gradient inequality, in Theorem 0.2 of A. Haraux,
"Positively homogeneous functions and the Łojasiewicz gradient inequality",
Annales Polonici Mathematici 87 (2005), 165–174, p. 165.
https://www.impan.pl/shop/publication/transaction/download/product/84782
We allow a positive multiplier and require an analytic function on all of E. -/
def Lojasiewicz : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : E → ℝ) (g : E → E), AnalyticOnNhd ℝ V Set.univ →
    (∀ x, HasGradientAt V (g x) x) → ∀ p, g p = 0 →
    ∃ a c r : ℝ, 0 < a ∧ a < 1 ∧ 0 < c ∧ 0 < r ∧
    ∀ z, ‖z - p‖ < r → c * |V z - V p| ^ (1 - a) ≤ ‖g z‖

/-- Limiting secant consequence of Theorem 7.1 of K. Kurdyka, T. Mostowski
and A. Parusiński, "Proof of the gradient conjecture of R. Thom",
Annals of Mathematics (2) 152 (2000), 763–792, pp. 781–782.
https://doi.org/10.2307/2661354
Use the ascending gradient of -V, parametrized by arc length. The published
finite-length conclusion for the radial projection implies a unit limit.
Only nonconstant trajectories converging to the critical origin are used. -/
def LimitingSecants : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : E → ℝ) (g : E → E), AnalyticOnNhd ℝ V Set.univ →
    (∀ x, HasGradientAt V (g x) x) → g 0 = 0 →
    ∀ X : ℝ → E, X 0 ≠ 0 → (∀ t : ℝ, 0 ≤ t → HasDerivAt X (-g (X t)) t) →
    Tendsto X atTop (𝓝 0) →
    ∃ e : E, ‖e‖ = 1 ∧ Tendsto (fun t => ‖X t‖⁻¹ • X t) atTop (𝓝 e)

end Dynamics.Cited
