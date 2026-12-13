import WeakShiftPenalty

open scoped BigOperators
namespace KuramotoCore.QuarterKernel

/-- Transfer an affine barycentric certificate to a nearby mass vector while
retaining the full off-critical diagonal penalty. -/
theorem weakShift_estimate (X Y t r scale flow : Fin 4 → ℝ)
    (slope slope' η : Fin 4 → Fin 4 → ℝ)
    (G N : Fin 4 → Fin 4 → Fin 4 → ℝ) (K L ε : ℝ)
    (hK : 0≤K) (hL : 0≤L)
    (hX : ∀i,1/16≤X i ∧ X i≤1) (ht : ∀ i,0≤t i)
    (hnorm : (∑i,X i*t i)=1) (hr : ∀ v,0≤r v) (hs : (∑v,r v)=1)
    (hη : ∀ i e,0≤η i e) (hN : ∀ i v w,0≤N i v w)
    (hflow : ∀ e,0≤flow e) (hm : ∀ i v,v≠2 → (1/2000:ℝ)≤N i v v)
    (hresp : -ε≤∑v,r v*(scale v*1+∑i,slope v i*t i))
    (hid : ∀i,(∑v,r v*slope' v i)+(∑v,r v*scale v)*Y i+
      (∑e,η i e*flow e)+gramPolynomial (G i) r+nonnegativePolynomial (N i) r=0)
    (hstep : ∀v i,slope v i+scale v*X i≤slope' v i+scale v*Y i+K*L) :
    (1-r 2)^2/6000≤ε+112*K*L := by
  let P := (1-r 2)^2/6000
  have hp : 0≤P := by dsimp [P]; positivity
  have hk : 0≤K*L := mul_nonneg hK hL
  have hu (i : Fin 4) :
      (∑v,r v*slope v i)+(∑v,r v*scale v)*X i≤(-P+112*K*L)*X i := by
    have h1 := Finset.sum_le_sum (s:=Finset.univ)
      (fun v _=>mul_le_mul_of_nonneg_left (hstep v i) (hr v))
    simp only [mul_add,Finset.sum_add_distrib,← mul_assoc,← Finset.sum_mul,hs,one_mul] at h1
    have h2 : P≤certificateRemainder flow r η G N i :=
      weakShift_penalty flow r η G N hr hs hη hN hflow hm i
    unfold certificateRemainder at h2
    have h3 := mul_le_mul_of_nonneg_left (hX i).2 hp
    have h4 := mul_le_mul_of_nonneg_left (hX i).1 hk
    linarith only [h1,h2,h3,h4,hk,hid i]
  have hs1 := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _=>mul_le_mul_of_nonneg_right (hu i) (ht i))
  simp only [add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum,hnorm,mul_one] at hs1
  have he : (∑v,r v*(scale v*1+∑i,slope v i*t i))=
      (∑v,r v*scale v)+∑i,(∑v,r v*slope v i)*t i := by
    simp only [mul_one,mul_add,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
  change P≤_
  linarith only [hresp,he,hs1]

theorem weakShift_affine (X Y lo hi lo' hi' t r scale flow : Fin 4 → ℝ)
    (β γ η : Fin 4 → Fin 4 → ℝ) (H G N : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (K L ε : ℝ) (hK : weakShiftSize scale β γ H≤K) (hL : 0≤L)
    (hX : ∀i,1/16≤X i ∧ X i≤1) (ht : ∀ i,0≤t i)
    (hnorm : (∑i,X i*t i)=1) (hr : ∀ v,0≤r v) (hs : (∑v,r v)=1)
    (hη : ∀ i e,0≤η i e) (hN : ∀ i v w,0≤N i v w)
    (hflow : ∀ e,0≤flow e) (hm : ∀ i v,v≠2 → (1/2000:ℝ)≤N i v v)
    (hresp : -ε≤∑v,r v*(scale v*1+∑i,linearSlope (fun _=>0) (β v) (γ v) (H v) X lo hi i*t i))
    (hid : ∀i,(∑v,r v*linearSlope (fun _=>0) (β v) (γ v) (H v) Y lo' hi' i)+
      (∑v,r v*scale v)*Y i+(∑e,η i e*flow e)+
      gramPolynomial (G i) r+nonnegativePolynomial (N i) r=0)
    (hclose : ∀i,|X i-Y i|≤L) (hlo : ∀i,|lo i-lo' i|≤L) (hhi : ∀i,|hi i-hi' i|≤L) :
    (1-r 2)^2/6000≤ε+112*K*L := by
  exact weakShift_estimate X Y t r scale flow
    (fun v i=>linearSlope (fun _=>0) (β v) (γ v) (H v) X lo hi i)
    (fun v i=>linearSlope (fun _=>0) (β v) (γ v) (H v) Y lo' hi' i)
    η G N K L ε ((weakShiftSize_nonneg scale β γ H).trans hK) hL hX ht hnorm hr hs
    hη hN hflow hm hresp hid
    (weakShift_slope scale β γ H X Y lo hi lo' hi' K L hK hL hclose hlo hhi)

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.weakShift_affine
