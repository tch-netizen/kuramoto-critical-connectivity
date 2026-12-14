import SmoothField
import CitedTheorems
import AllSquares

/-!
# Limiting secants in a translated chart

The analytic input is used only with the translated potential and its
actual gradient. The change of origin leaves the gradient unchanged after
composition with translation. No square or degree hypothesis is needed
for this step.
-/

open Set Filter Topology
open scoped ContDiff
namespace Dynamics

theorem ChartFlow.secants_of_analytic {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hK : Cited.LimitingSecants) (f : ChartFlow E) (V : E → ℝ)
    (hV : ContDiff ℝ ω V) (hg : ∀ y, HasGradientAt V (-(f.F y)) y)
    (p : E) (hp : f.F p = 0) :
    (f.atPoint p).HasSecants := by
  let W := fun y : E => V (p + y)
  let g := fun y : E => -((f.atPoint p).F y)
  have ha : ContDiff ℝ ω W := hV.comp (contDiff_const.add contDiff_id)
  have hW (y : E) : HasGradientAt W (g y) y := by
    have h : HasFDerivAt (fun z : E => p + z) (ContinuousLinearMap.id ℝ E) y :=
      (hasFDerivAt_id (𝕜 := ℝ) y).const_add p
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (hg (p + y)).hasFDerivAt.comp y h
  have hz : g 0 = 0 := by simp [g, hp]
  intro x hx ht
  refine hK W g ha.analyticOnNhd hW hz (fun s => (f.atPoint p).φ s x) ?_ ?_ ht
  · exact ne_of_eq_of_ne ((f.atPoint p).init x) hx
  · intro t h
    unfold g
    rw [neg_neg]
    exact (f.atPoint p).ode x t h

namespace Quarter
variable {n : ℕ}

theorem graph_secants (hK : Cited.LimitingSecants) (G : Graph n) :
    SquareSecants G (graph_flow G) := by
  intro p hp
  refine ChartFlow.secants_of_analytic hK (graph_flow G) (potential G)
    (potential_contDiff G) (potential_gradient G) p ?_
  apply L_injective n
  rw [graph_flow_velocity, L_torqueField, zero_add, map_zero]
  exact funext hp.2.1

#print axioms ChartFlow.secants_of_analytic
#print axioms graph_secants
end Quarter
end Dynamics
