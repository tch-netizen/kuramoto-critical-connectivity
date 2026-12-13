import RootMass1Cancellation
import RootMass1Covariance

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootMass1.Vertex2
open Critical

theorem vertex_nonneg (q : ℝ) (X lo hi t z C : Fin 4→ℝ) (ω : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (hf : MomentFeasible X lo hi t z C ω) :
    0≤scales q 2*ω+∑ i,linearSlope (fun _ => 0) (beta q 2) (gamma q 2)
      (massCoefficients q 2) X lo hi i*t i := by
  rw [scales_eq,massCoefficients_eq]
  apply matrix_linear_nonnegative X lo hi (beta q 2) (gamma q 2) (cov q 2)
    (cosMatrix q 2) (sinMatrix q 2) t z C ω hf (beta_nonneg q hq 2) (gamma_nonneg q 2)
  · intro e
    fin_cases e
    · exact cov0_nonneg q X t z C hq (hf.2.2.2.2.1 0)
    · exact cov1_nonneg q X t z C hq (hf.2.2.2.2.1 1)
    · exact cov2_nonneg q X t z C hq (hf.2.2.2.2.1 2)
    · exact cov3_nonneg q X t z C hq (hf.2.2.2.2.1 3)
  · exact cosMatrix_nonneg q X t (cosineMoment z C) ω hq hf.2.2.2.2.2.1
  · exact sinMatrix_nonneg q X t (sineMoment z C) ω hq hf.2.2.2.2.2.2
  · exact matrixZ_zero q
  · exact matrixC_zero q

end KuramotoCore.QuarterKernel.RootMass1.Vertex2
#print axioms KuramotoCore.QuarterKernel.RootMass1.Vertex2.vertex_nonneg
