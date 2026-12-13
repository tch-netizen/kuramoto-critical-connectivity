import WeightedRootGeneric
import RootMass1Density
import RootResponseGram1

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootMass1

theorem weighted_vertex_lower (q : ℝ) (X lo hi t z C : Fin 4→ℝ) (ω : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (hlo : ∀ i,lo i*t i≤z i) (hhi : ∀ i,z i≤hi i*t i)
    (hcov : ∀ e y,0≤covarianceQuad X t z C e y) (v : Fin 4) :
    responsePair (cosMatrix q v) X t (cosineMoment z C) ω+
      responsePair (sinMatrix q v) X t (sineMoment z C) ω≤
    scales q v*ω+∑ i,linearSlope (fun _ => 0) (beta q v) (gamma q v)
      (massCoefficients q v) X lo hi i*t i := by
  fin_cases v
  · have hh := weighted_gram_response_lower X lo hi (beta q 0) (gamma q 0) t z C ω
      Vertex0.covGram Vertex0.delta Vertex0.sign Vertex0.cosGram Vertex0.sinGram
      (beta_nonneg q hq 0) (gamma_nonneg q 0) hlo hhi hcov
    rw [← RootResponseGram1.cos_gram_0 q,← RootResponseGram1.sin_gram_0 q,Vertex0.parameter_identity] at hh
    exact hh
  · have hh := weighted_gram_response_lower X lo hi (beta q 1) (gamma q 1) t z C ω
      Vertex1.covGram Vertex1.delta Vertex1.sign Vertex1.cosGram Vertex1.sinGram
      (beta_nonneg q hq 1) (gamma_nonneg q 1) hlo hhi hcov
    rw [← RootResponseGram1.cos_gram_1 q,← RootResponseGram1.sin_gram_1 q,Vertex1.parameter_identity] at hh
    exact hh
  · rw [scales_eq,massCoefficients_eq]
    apply weighted_critical_response_lower X lo hi (beta q 2) (gamma q 2) t z C ω (cov q 2)
      (cosMatrix q 2) (sinMatrix q 2) (beta_nonneg q hq 2) (gamma_nonneg q 2) hlo hhi
    · intro e
      fin_cases e
      · exact Critical.cov0_nonneg q X t z C hq (hcov 0)
      · exact Critical.cov1_nonneg q X t z C hq (hcov 1)
      · exact Critical.cov2_nonneg q X t z C hq (hcov 2)
      · exact Critical.cov3_nonneg q X t z C hq (hcov 3)
    · exact Critical.matrixZ_zero q
    · exact Critical.matrixC_zero q
  · have hh := weighted_gram_response_lower X lo hi (beta q 3) (gamma q 3) t z C ω
      Vertex3.covGram Vertex3.delta Vertex3.sign Vertex3.cosGram Vertex3.sinGram
      (beta_nonneg q hq 3) (gamma_nonneg q 3) hlo hhi hcov
    rw [← RootResponseGram1.cos_gram_3 q,← RootResponseGram1.sin_gram_3 q,Vertex3.parameter_identity] at hh
    exact hh

theorem weighted_floor_excess (r t z C : Fin 4→ℝ) (ω δ ε : ℝ)
    (hr : ∀ v,0≤r v) (hrsum : (∑ v,r v)=1)
    (hflow : ∀ e,0≤flow S7Explicit.canonicalQ r e)
    (hX : ∀ i,baryField (massVertices S7Explicit.canonicalQ) r i≤1)
    (ht : ∀ i,0≤t i)
    (hlo : ∀ i,(baryField (lowerVertices S7Explicit.canonicalQ) r i+δ)*t i≤z i)
    (hhi : ∀ i,z i≤baryField (upperVertices S7Explicit.canonicalQ) r i*t i)
    (hnorm : (∑i,baryField (massVertices S7Explicit.canonicalQ) r i*t i)=1)
    (hcov : ∀ e y,0≤covarianceQuad (baryField (massVertices S7Explicit.canonicalQ) r) t z C e y)
    (hδ : 0≤δ) (hω : 1≤ω)
    (hresponse : -ε≤
      responsePair (fun i j => ∑v,r v*cosMatrix S7Explicit.canonicalQ v i j)
        (baryField (massVertices S7Explicit.canonicalQ) r) t (cosineMoment z C) ω+
      responsePair (fun i j => ∑v,r v*sinMatrix S7Explicit.canonicalQ v i j)
        (baryField (massVertices S7Explicit.canonicalQ) r) t (sineMoment z C) ω) :
    3*δ≤2*(ω-1)+ε := by
  let q := S7Explicit.canonicalQ
  let X := baryField (massVertices q) r
  let lo := baryField (lowerVertices q) r
  let hi := baryField (upperVertices q) r
  have hw := weighted_root_floor_gain X lo hi t z C r (scales q)
    (beta q) (gamma q) (massCoefficients q) (cosMatrix q) (sinMatrix q) ω δ ε hr
    (weighted_vertex_lower q X _ hi t z C ω RootCriticalAliases.root_box hlo hhi hcov) hresponse
  have hp := aggregate_remainder_estimate X t r (scales q) (flow q r)
    (fun v i => linearSlope (fun _ => 0) (beta q v) (gamma q v)
      (massCoefficients q v) X lo hi i)
    (beta q) eta remainderGram (remainderPositive q) ω δ ε hnorm hw (polynomial_identity r)
  exact weighted_root_penalty_bound X t r (scales q) (beta q) ω δ ε _ ht hX hnorm hr hrsum
    (beta_uniform_margin q RootCriticalAliases.root_box) (scales_upper q RootCriticalAliases.root_box)
    hω hδ (Finset.sum_nonneg (fun i _ => mul_nonneg (ht i)
      (certificateRemainder_nonneg _ _ _ _ _ hr eta_nonneg
        (remainder_nonneg q RootCriticalAliases.root_box) hflow i))) hp

end KuramotoCore.QuarterKernel.RootMass1
#print axioms KuramotoCore.QuarterKernel.RootMass1.weighted_vertex_lower
#print axioms KuramotoCore.QuarterKernel.RootMass1.weighted_floor_excess
