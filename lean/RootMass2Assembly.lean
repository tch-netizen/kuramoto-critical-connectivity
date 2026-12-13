import RootMass2Remainder
import RootMass2Vertex0
import RootMass2Vertex1
import RootMass2Vertex2
import RootMass2Vertex3
import RootMassPolynomialIdentity
import RootCriticalAliases

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootMass2
open RootAlgebraicIntervals

noncomputable def flow (q : ℝ) (r : Fin 4→ℝ) (e : Fin 4) : ℝ :=
  baryField (massVertices q) r (edgeLeft e)*baryField (massVertices q) r (edgeRight e)-
    baryField (massVertices q) r 0*baryField (lowerVertices q) r 0

theorem flow_polynomial (q : ℝ) (r : Fin 4→ℝ) (e : Fin 4) :
    coefficientPolynomial (flowCoefficients q e) r=flow q r e := by
  rw [flowCoefficients_eq]
  simp only [coefficientPolynomial,sub_mul,Finset.sum_sub_distrib]
  change coefficientPolynomial
      (matrixCoefficients (fun v u => massVertices q v (edgeLeft e)*massVertices q u (edgeRight e))) r-
    coefficientPolynomial
      (matrixCoefficients (fun v u => massVertices q v 0*lowerVertices q u 0)) r=flow q r e
  rw [coefficientPolynomial_product,coefficientPolynomial_product]
  rfl

theorem profile_polynomial (q : ℝ) (r : Fin 4→ℝ) (i : Fin 4) :
    coefficientPolynomial (profileCoefficients q i) r=
      (∑ v,r v*linearSlope (fun _ => 0) (beta q v) (gamma q v) (massCoefficients q v)
        (baryField (massVertices q) r) (baryField (lowerVertices q) r)
        (baryField (upperVertices q) r) i)+
      (∑ v,r v*scales q v)*baryField (massVertices q) r i := by
  rw [profileCoefficients_eq,coefficientPolynomial_matrix,barycentric_coefficient_expansion]
  simp_rw [coefficientValues_eq]

theorem polynomial_identity (r : Fin 4→ℝ) (i : Fin 4) :
    (∑ v,r v*linearSlope (fun _ => 0) (beta S7Explicit.canonicalQ v)
      (gamma S7Explicit.canonicalQ v) (massCoefficients S7Explicit.canonicalQ v)
      (baryField (massVertices S7Explicit.canonicalQ) r)
      (baryField (lowerVertices S7Explicit.canonicalQ) r)
      (baryField (upperVertices S7Explicit.canonicalQ) r) i)+
      (∑ v,r v*scales S7Explicit.canonicalQ v)*baryField (massVertices S7Explicit.canonicalQ) r i+
      (∑ e,eta i e*flow S7Explicit.canonicalQ r e)+gramPolynomial (remainderGram i) r+
      nonnegativePolynomial (remainderPositive S7Explicit.canonicalQ i) r=0 := by
  have h := polynomial_identity_of_coefficients
    (profileCoefficients S7Explicit.canonicalQ i) (flowCoefficients S7Explicit.canonicalQ)
    (eta i) r (remainderGram i) (remainderPositive S7Explicit.canonicalQ i) (remainder_identity i)
  simpa only [profile_polynomial,flow_polynomial] using h

theorem vertex_nonneg (q : ℝ) (X lo hi t z C : Fin 4→ℝ) (ω : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (hf : MomentFeasible X lo hi t z C ω) (v : Fin 4) :
    0≤scales q v*ω+∑ i,linearSlope (fun _ => 0) (beta q v) (gamma q v)
      (massCoefficients q v) X lo hi i*t i := by
  fin_cases v
  · exact Vertex0.vertex_nonneg q X lo hi t z C ω hq hf
  · exact Vertex1.vertex_nonneg q X lo hi t z C ω hq hf
  · exact Vertex2.vertex_nonneg q X lo hi t z C ω hq hf
  · exact Vertex3.vertex_nonneg q X lo hi t z C ω hq hf

theorem response_bound (r t z C : Fin 4→ℝ) (ω : ℝ)
    (hr : ∀ v,0≤r v) (hrsum : (∑ v,r v)=1)
    (hflow : ∀ e,0≤flow S7Explicit.canonicalQ r e)
    (hf : MomentFeasible (baryField (massVertices S7Explicit.canonicalQ) r)
      (baryField (lowerVertices S7Explicit.canonicalQ) r)
      (baryField (upperVertices S7Explicit.canonicalQ) r) t z C ω) : 1≤ω := by
  apply global_quadratic_certificate_bound
    (baryField (massVertices S7Explicit.canonicalQ) r) t r (scales S7Explicit.canonicalQ)
    (flow S7Explicit.canonicalQ r)
    (fun v i => linearSlope (fun _ => 0) (beta S7Explicit.canonicalQ v)
      (gamma S7Explicit.canonicalQ v) (massCoefficients S7Explicit.canonicalQ v)
      (baryField (massVertices S7Explicit.canonicalQ) r)
      (baryField (lowerVertices S7Explicit.canonicalQ) r)
      (baryField (upperVertices S7Explicit.canonicalQ) r) i)
    eta remainderGram (remainderPositive S7Explicit.canonicalQ) ω 1 hf.1 hf.2.2.2.1 hr hrsum
    (scales_lower _ RootCriticalAliases.root_box) eta_nonneg
    (remainder_nonneg _ RootCriticalAliases.root_box) hflow
  · exact vertex_nonneg _ _ _ _ _ _ _ _ RootCriticalAliases.root_box hf
  · intro i
    simpa only [one_mul] using polynomial_identity r i

end KuramotoCore.QuarterKernel.RootMass2
#print axioms KuramotoCore.QuarterKernel.RootMass2.flow_polynomial
#print axioms KuramotoCore.QuarterKernel.RootMass2.profile_polynomial
#print axioms KuramotoCore.QuarterKernel.RootMass2.polynomial_identity
#print axioms KuramotoCore.QuarterKernel.RootMass2.vertex_nonneg
#print axioms KuramotoCore.QuarterKernel.RootMass2.response_bound
