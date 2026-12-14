import SmoothField

/-! Regularity of the velocity and of the trajectory as a function of time. -/

noncomputable section
open InnerProductSpace
open scoped ContDiff
namespace Dynamics

theorem smooth_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {X : ℝ → E} (hF : ContDiff ℝ ∞ F)
    (hX : ∀ t, HasDerivAt X (F (X t)) t) :
    ContDiff ℝ ∞ X := by
  have hd : Differentiable ℝ X := fun t => (hX t).differentiableAt
  have he : deriv X = F ∘ X := funext fun t => (hX t).deriv
  apply contDiff_infty.mpr
  intro k
  induction k with
  | zero => exact contDiff_zero.mpr hd.continuous
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, he]
    exact ⟨hd, by simp, (contDiff_infty.mp hF k).comp ih⟩

namespace Quarter
variable {n : ℕ}

theorem graph_velocity_analytic (G : Graph n) : ContDiff ℝ ω (graph_flow G).F := by
  have he : (graph_flow G).F = fun x => -gradient (potential G) x := by
    funext x
    rw [(potential_gradient G x).gradient, neg_neg, graph_flow_velocity]
  rw [he]
  have hd : ContDiff ℝ ω (fderiv ℝ (potential G)) :=
    (potential_contDiff G).fderiv_right (by simp)
  let R : NormedSpace.Dual ℝ (H n) →L[ℝ] H n :=
    (toDual ℝ (H n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact (R.contDiff.comp hd).neg

theorem graph_flow_smooth_time (G : Graph n) (x : H n) :
    ContDiff ℝ ∞ (fun t => (graph_flow G).φ t x) :=
  smooth_solution ((graph_velocity_analytic G).of_le (by simp)) (graph_flow_ode G x)

#print axioms graph_velocity_analytic
#print axioms graph_flow_smooth_time
end Quarter
end Dynamics
