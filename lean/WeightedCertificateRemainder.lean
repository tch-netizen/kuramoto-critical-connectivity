import QuarterFloorPenalty
import WeightedResponseCertificate

open scoped BigOperators
namespace KuramotoCore.QuarterKernel

/-- The polynomial remainder only needs one aggregate dual lower bound. -/
theorem aggregate_remainder_estimate
    (X t r scale flow : Fin 4→ℝ) (slope β η : Fin 4→Fin 4→ℝ)
    (G N : Fin 4→Fin 4→Fin 4→ℝ) (ω δ ε : ℝ)
    (hnorm : (∑i,X i*t i)=1)
    (haggregate : δ*(∑v,r v*(∑i,β v i*t i))-ε≤
      ∑v,r v*(scale v*ω+∑i,slope v i*t i))
    (hid : ∀i,(∑v,r v*slope v i)+(∑v,r v*scale v)*X i+
      (∑e,η i e*flow e)+gramPolynomial (G i) r+nonnegativePolynomial (N i) r=0) :
    (∑i,t i*certificateRemainder flow r η G N i)+
      δ*(∑v,r v*(∑i,β v i*t i))≤(∑v,r v*scale v)*(ω-1)+ε := by
  have he : (∑v,r v*(scale v*ω+∑i,slope v i*t i))=
      (∑v,r v*scale v)*ω+∑i,(∑v,r v*slope v i)*t i := by
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro v _
      ring
    · apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro v _
      ring
  have hi (i : Fin 4) : (∑v,r v*slope v i)*t i=
      -(∑v,r v*scale v)*(X i*t i)-t i*certificateRemainder flow r η G N i := by
    have hh := hid i
    have hs : (∑v,r v*slope v i)=
        -(∑v,r v*scale v)*X i-certificateRemainder flow r η G N i := by
      unfold certificateRemainder
      linarith only [hh]
    rw [hs]
    ring
  rw [he] at haggregate
  simp_rw [hi] at haggregate
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,hnorm,mul_one] at haggregate
  linarith only [haggregate]

end KuramotoCore.QuarterKernel
#print axioms KuramotoCore.QuarterKernel.aggregate_remainder_estimate
