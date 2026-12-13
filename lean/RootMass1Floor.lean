import RootMass1Rigidity
import QuarterFloorPenalty

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootMass1

theorem floor_remainder_estimate (r t z C : Fin 4→ℝ) (ω δ : ℝ)
    (hr : ∀ v,0≤r v)
    (hf : MomentFeasible (baryField (massVertices S7Explicit.canonicalQ) r)
      (baryField (lowerVertices S7Explicit.canonicalQ) r)
      (baryField (upperVertices S7Explicit.canonicalQ) r) t z C ω)
    (hextra : ∀ i,(baryField (lowerVertices S7Explicit.canonicalQ) r i+δ)*t i≤z i) :
    (∑ i,t i*certificateRemainder (flow S7Explicit.canonicalQ r) r eta remainderGram
      (remainderPositive S7Explicit.canonicalQ) i)+
      δ*(∑ v,r v*(∑ i,beta S7Explicit.canonicalQ v i*t i))≤
        (∑ v,r v*scales S7Explicit.canonicalQ v)*(ω-1) := by
  have hf' : MomentFeasible (baryField (massVertices S7Explicit.canonicalQ) r)
      (fun i => baryField (lowerVertices S7Explicit.canonicalQ) r i+δ)
      (baryField (upperVertices S7Explicit.canonicalQ) r) t z C ω :=
    ⟨hf.1,hextra,hf.2.2⟩
  apply weighted_remainder_estimate_with_floor_gain
    (baryField (massVertices S7Explicit.canonicalQ) r) t r (scales S7Explicit.canonicalQ)
    (flow S7Explicit.canonicalQ r)
    (fun v i => linearSlope (fun _ => 0) (beta S7Explicit.canonicalQ v)
      (gamma S7Explicit.canonicalQ v) (massCoefficients S7Explicit.canonicalQ v)
      (baryField (massVertices S7Explicit.canonicalQ) r)
      (baryField (lowerVertices S7Explicit.canonicalQ) r)
      (baryField (upperVertices S7Explicit.canonicalQ) r) i)
    (beta S7Explicit.canonicalQ) eta remainderGram (remainderPositive S7Explicit.canonicalQ)
    ω δ hf.2.2.2.1 hr
  · intro v
    exact linear_certificate_floor_gain _ _ _ _ _ _ _ _ _ _ _ hf.1
      (beta_nonneg _ RootCriticalAliases.root_box v) (fun _ => le_rfl)
      (vertex_nonneg _ _ _ _ _ _ _ _ RootCriticalAliases.root_box hf' v)
  · exact polynomial_identity r

theorem no_stronger_floor (r t z C : Fin 4→ℝ) (ω δ : ℝ)
    (hr : ∀ v,0≤r v) (hrsum : (∑ v,r v)=1)
    (hflow : ∀ e,0≤flow S7Explicit.canonicalQ r e)
    (hf : MomentFeasible (baryField (massVertices S7Explicit.canonicalQ) r)
      (baryField (lowerVertices S7Explicit.canonicalQ) r)
      (baryField (upperVertices S7Explicit.canonicalQ) r) t z C ω)
    (hextra : ∀ i,(baryField (lowerVertices S7Explicit.canonicalQ) r i+δ)*t i≤z i)
    (hδ : 0<δ) (hω : ω≤1) : False := by
  obtain ⟨hw,hr2,_⟩ := response_rigidity r t z C ω hr hrsum hflow hf hω
  have h := floor_remainder_estimate r t z C ω δ hr hf hextra
  rw [hw,sub_self,mul_zero] at h
  have hβ := beta_nonneg S7Explicit.canonicalQ RootCriticalAliases.root_box
  have hb (v : Fin 4) : 0≤∑ i,beta S7Explicit.canonicalQ v i*t i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hβ v i) (hf.1 i))
  obtain ⟨i,hi⟩ : ∃ i,0<t i := by
    by_contra hh
    push_neg at hh
    have hz : ∀ i,t i=0 := fun i => le_antisymm (hh i) (hf.1 i)
    have hn := hf.2.2.2.1
    simp only [hz,mul_zero,Finset.sum_const_zero] at hn
    norm_num at hn
  have hcrit : 0<∑ j,beta S7Explicit.canonicalQ 2 j*t j := by
    have hp : 0<beta S7Explicit.canonicalQ 2 i :=
      lt_of_lt_of_le (by norm_num) (critical_beta_margin _ RootCriticalAliases.root_box i)
    exact lt_of_lt_of_le (mul_pos hp hi)
      (Finset.single_le_sum (fun j _ => mul_nonneg (hβ 2 j) (hf.1 j)) (Finset.mem_univ i))
  have hB : 0<∑ v,r v*(∑ j,beta S7Explicit.canonicalQ v j*t j) := by
    have hs : r 2*(∑ j,beta S7Explicit.canonicalQ 2 j*t j)≤
        ∑ v,r v*(∑ j,beta S7Explicit.canonicalQ v j*t j) :=
      Finset.single_le_sum (fun v _ => mul_nonneg (hr v) (hb v)) (Finset.mem_univ 2)
    rw [hr2,one_mul] at hs
    exact hcrit.trans_le hs
  have hR : 0≤∑ i,t i*certificateRemainder (flow S7Explicit.canonicalQ r) r eta remainderGram
      (remainderPositive S7Explicit.canonicalQ) i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hf.1 i)
      (certificateRemainder_nonneg _ _ _ _ _ hr eta_nonneg
        (remainder_nonneg _ RootCriticalAliases.root_box) hflow i))
  have hp := mul_pos hδ hB
  linarith only [h,hR,hp]

end KuramotoCore.QuarterKernel.RootMass1
#print axioms KuramotoCore.QuarterKernel.RootMass1.floor_remainder_estimate
#print axioms KuramotoCore.QuarterKernel.RootMass1.no_stronger_floor
