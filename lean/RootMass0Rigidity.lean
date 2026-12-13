import RootMass0Assembly
import RootMass0Margins
import QuarterCertificateRigidity

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootMass0

/-- Equality fixes the mass vertex and the vanishing quarter variance. It does
not assert finitely many profile values inside the active quarters. -/
theorem response_rigidity (r t z C : Fin 4→ℝ) (ω : ℝ)
    (hr : ∀ v,0≤r v) (hrsum : (∑ v,r v)=1)
    (hflow : ∀ e,0≤flow S7Explicit.canonicalQ r e)
    (hf : MomentFeasible (baryField (massVertices S7Explicit.canonicalQ) r)
      (baryField (lowerVertices S7Explicit.canonicalQ) r)
      (baryField (upperVertices S7Explicit.canonicalQ) r) t z C ω)
    (hω : ω≤1) : ω=1 ∧ r 2=1 ∧ t 3=0 := by
  apply global_quadratic_certificate_rigidity
    (baryField (massVertices S7Explicit.canonicalQ) r) t r (scales S7Explicit.canonicalQ)
    (flow S7Explicit.canonicalQ r)
    (fun v i => linearSlope (fun _ => 0) (beta S7Explicit.canonicalQ v)
      (gamma S7Explicit.canonicalQ v) (massCoefficients S7Explicit.canonicalQ v)
      (baryField (massVertices S7Explicit.canonicalQ) r)
      (baryField (lowerVertices S7Explicit.canonicalQ) r)
      (baryField (upperVertices S7Explicit.canonicalQ) r) i)
    eta remainderGram (remainderPositive S7Explicit.canonicalQ) ω 3 hf.1 hf.2.2.2.1 hr hrsum
    (scales_lower _ RootCriticalAliases.root_box) eta_nonneg
    (remainder_nonneg _ RootCriticalAliases.root_box) hflow
  · exact vertex_nonneg _ _ _ _ _ _ _ _ RootCriticalAliases.root_box hf
  · exact polynomial_identity r
  · exact hω
  · exact remainder_diag_pos _ RootCriticalAliases.root_box
  · exact remainder_zero_pos _ RootCriticalAliases.root_box

theorem response_remainder_estimate (r t z C : Fin 4→ℝ) (ω : ℝ)
    (hr : ∀ v,0≤r v)
    (hf : MomentFeasible (baryField (massVertices S7Explicit.canonicalQ) r)
      (baryField (lowerVertices S7Explicit.canonicalQ) r)
      (baryField (upperVertices S7Explicit.canonicalQ) r) t z C ω) :
    (∑ i,t i*certificateRemainder (flow S7Explicit.canonicalQ r) r eta remainderGram
      (remainderPositive S7Explicit.canonicalQ) i)≤
        (∑ v,r v*scales S7Explicit.canonicalQ v)*(ω-1) := by
  apply weighted_remainder_estimate
    (baryField (massVertices S7Explicit.canonicalQ) r) t r (scales S7Explicit.canonicalQ)
    (flow S7Explicit.canonicalQ r)
    (fun v i => linearSlope (fun _ => 0) (beta S7Explicit.canonicalQ v)
      (gamma S7Explicit.canonicalQ v) (massCoefficients S7Explicit.canonicalQ v)
      (baryField (massVertices S7Explicit.canonicalQ) r)
      (baryField (lowerVertices S7Explicit.canonicalQ) r)
      (baryField (upperVertices S7Explicit.canonicalQ) r) i)
    eta remainderGram (remainderPositive S7Explicit.canonicalQ) ω hf.2.2.2.1 hr
  · exact vertex_nonneg _ _ _ _ _ _ _ _ RootCriticalAliases.root_box hf
  · exact polynomial_identity r

end KuramotoCore.QuarterKernel.RootMass0
#print axioms KuramotoCore.QuarterKernel.RootMass0.response_rigidity
#print axioms KuramotoCore.QuarterKernel.RootMass0.response_remainder_estimate
