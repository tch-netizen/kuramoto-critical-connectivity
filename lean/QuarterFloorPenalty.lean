import QuarterCertificateRigidity

open scoped BigOperators
namespace KuramotoCore.QuarterKernel

theorem linear_certificate_floor_gain (X lo base hi β γ : Fin 4→ℝ)
    (H : Fin 4→Fin 4→ℝ) (t : Fin 4→ℝ) (scale ω δ : ℝ)
    (ht : ∀ i,0≤t i) (hβ : ∀ i,0≤β i) (hlo : ∀ i,base i+δ≤lo i)
    (hc : 0≤scale*ω+∑ i,linearSlope (fun _ => 0) β γ H X lo hi i*t i) :
    δ*(∑ i,β i*t i)≤scale*ω+∑ i,linearSlope (fun _ => 0) β γ H X base hi i*t i := by
  have he (i : Fin 4) :
      linearSlope (fun _ => 0) β γ H X base hi i*t i=
      linearSlope (fun _ => 0) β γ H X lo hi i*t i+β i*t i*(lo i-base i) := by
    unfold linearSlope
    ring
  have hh : δ*(∑ i,β i*t i)≤∑ i,β i*t i*(lo i-base i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hn := mul_nonneg (hβ i) (ht i)
    have hl : δ≤lo i-base i := by linarith only [hlo i]
    nlinarith only [mul_le_mul_of_nonneg_left hl hn]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  linarith only [hh,hc]

theorem weighted_remainder_estimate_with_floor_gain
    (X t r scale flow : Fin 4→ℝ) (slope β η : Fin 4→Fin 4→ℝ)
    (G N : Fin 4→Fin 4→Fin 4→ℝ) (ω δ : ℝ)
    (hnorm : (∑ i,X i*t i)=1) (hr : ∀ v,0≤r v)
    (hc : ∀ v,δ*(∑ i,β v i*t i)≤scale v*ω+∑ i,slope v i*t i)
    (hid : ∀ i,(∑ v,r v*slope v i)+(∑ v,r v*scale v)*X i+
      (∑ e,η i e*flow e)+gramPolynomial (G i) r+nonnegativePolynomial (N i) r=0) :
    (∑ i,t i*certificateRemainder flow r η G N i)+
      δ*(∑ v,r v*(∑ i,β v i*t i))≤(∑ v,r v*scale v)*(ω-1) := by
  have hn : δ*(∑ v,r v*(∑ i,β v i*t i))≤
      ∑ v,r v*(scale v*ω+∑ i,slope v i*t i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    have h := mul_le_mul_of_nonneg_left (hc v) (hr v)
    nlinarith only [h]
  have he : (∑ v,r v*(scale v*ω+∑ i,slope v i*t i))=
      (∑ v,r v*scale v)*ω+∑ i,(∑ v,r v*slope v i)*t i := by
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
  have hi (i : Fin 4) : (∑ v,r v*slope v i)*t i=
      -(∑ v,r v*scale v)*(X i*t i)-t i*certificateRemainder flow r η G N i := by
    have hh := hid i
    have hs : (∑ v,r v*slope v i)=
        -(∑ v,r v*scale v)*X i-certificateRemainder flow r η G N i := by
      unfold certificateRemainder
      linarith only [hh]
    rw [hs]
    ring
  rw [he] at hn
  simp_rw [hi] at hn
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,hnorm,mul_one] at hn
  linarith only [hn]

end KuramotoCore.QuarterKernel
#print axioms KuramotoCore.QuarterKernel.linear_certificate_floor_gain
#print axioms KuramotoCore.QuarterKernel.weighted_remainder_estimate_with_floor_gain
