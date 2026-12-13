import RootMass1Floor
import RootMass1UniformBeta
import QuarterFloorQuantitative

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootMass1

theorem floor_excess_bound (r t z C : Fin 4→ℝ) (ω δ : ℝ)
    (hr : ∀ v,0≤r v) (hrsum : (∑ v,r v)=1)
    (hflow : ∀ e,0≤flow S7Explicit.canonicalQ r e)
    (hf : MomentFeasible (baryField (massVertices S7Explicit.canonicalQ) r)
      (baryField (lowerVertices S7Explicit.canonicalQ) r)
      (baryField (upperVertices S7Explicit.canonicalQ) r) t z C ω)
    (hextra : ∀ i,(baryField (lowerVertices S7Explicit.canonicalQ) r i+δ)*t i≤z i)
    (hX : ∀ i,baryField (massVertices S7Explicit.canonicalQ) r i≤1)
    (hδ : 0≤δ) : δ≤(2/3:ℝ)*(ω-1) := by
  apply uniform_floor_bound (baryField (massVertices S7Explicit.canonicalQ) r) t r
    (scales S7Explicit.canonicalQ) (beta S7Explicit.canonicalQ) ω δ
    (∑ i,t i*certificateRemainder (flow S7Explicit.canonicalQ r) r eta remainderGram
      (remainderPositive S7Explicit.canonicalQ) i)
    hf.1 hX hf.2.2.2.1 hr hrsum
    (beta_uniform_margin _ RootCriticalAliases.root_box)
    (scales_upper _ RootCriticalAliases.root_box)
    (response_bound r t z C ω hr hrsum hflow hf) hδ
  · exact Finset.sum_nonneg (fun i _ => mul_nonneg (hf.1 i)
      (certificateRemainder_nonneg _ _ _ _ _ hr eta_nonneg
        (remainder_nonneg _ RootCriticalAliases.root_box) hflow i))
  · exact floor_remainder_estimate r t z C ω δ hr hf hextra

end KuramotoCore.QuarterKernel.RootMass1
#print axioms KuramotoCore.QuarterKernel.RootMass1.floor_excess_bound
