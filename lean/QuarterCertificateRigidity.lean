import QuarterGlobalCertificate

open scoped BigOperators

namespace KuramotoCore.QuarterKernel

noncomputable def certificateRemainder (flow r : Fin 4 → ℝ) (η : Fin 4 → Fin 4 → ℝ)
    (G N : Fin 4 → Fin 4 → Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  gramPolynomial (G i) r+nonnegativePolynomial (N i) r+∑ e,η i e*flow e

theorem weighted_remainder_estimate
    (X t r scale flow : Fin 4 → ℝ) (slope η : Fin 4 → Fin 4 → ℝ)
    (G N : Fin 4 → Fin 4 → Fin 4 → ℝ) (ω : ℝ)
    (hnorm : (∑ i,X i*t i)=1) (hr : ∀ v,0≤r v)
    (hc : ∀ v,0≤scale v*ω+∑ i,slope v i*t i)
    (hid : ∀ i,(∑ v,r v*slope v i)+(∑ v,r v*scale v)*X i+
      (∑ e,η i e*flow e)+gramPolynomial (G i) r+nonnegativePolynomial (N i) r=0) :
    (∑ i,t i*certificateRemainder flow r η G N i)≤(∑ v,r v*scale v)*(ω-1) := by
  have hn : 0≤∑ v,r v*(scale v*ω+∑ i,slope v i*t i) :=
    Finset.sum_nonneg (fun v _ => mul_nonneg (hr v) (hc v))
  have he : (∑ v,r v*(scale v*ω+∑ i,slope v i*t i))=
      (∑ v,r v*scale v)*ω+∑ i,(∑ v,r v*slope v i)*t i := by
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro v _hv
      ring
    · apply Finset.sum_congr rfl
      intro i _hi
      apply Finset.sum_congr rfl
      intro v _hv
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
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,hnorm,mul_one] at hn
  linarith only [hn]

theorem certificateRemainder_nonneg (flow r : Fin 4 → ℝ) (η : Fin 4 → Fin 4 → ℝ)
    (G N : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hr : ∀ v,0≤r v) (hη : ∀ i e,0≤η i e) (hN : ∀ i v w,0≤N i v w)
    (hflow : ∀ e,0≤flow e) (i : Fin 4) : 0≤certificateRemainder flow r η G N i :=
  add_nonneg (add_nonneg (gramPolynomial_nonneg _ _)
    (nonnegativePolynomial_nonneg _ _ (hN i) hr))
      (Finset.sum_nonneg (fun e _ => mul_nonneg (hη i e) (hflow e)))

theorem remainder_diagonal_le (flow r : Fin 4 → ℝ) (η : Fin 4 → Fin 4 → ℝ)
    (G N : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hr : ∀ v,0≤r v) (hη : ∀ i e,0≤η i e) (hN : ∀ i v w,0≤N i v w)
    (hflow : ∀ e,0≤flow e) (i v : Fin 4) :
    N i v v*r v*r v≤certificateRemainder flow r η G N i := by
  have hterm (a b : Fin 4) : 0≤N i a b*r a*r b :=
    mul_nonneg (mul_nonneg (hN i a b) (hr a)) (hr b)
  have h1 : N i v v*r v*r v≤∑ w,N i v w*r v*r w :=
    Finset.single_le_sum (fun w _ => hterm v w) (Finset.mem_univ v)
  have h2 : (∑ w,N i v w*r v*r w)≤nonnegativePolynomial (N i) r :=
    Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun b _ => hterm a b)) (Finset.mem_univ v)
  have h3 := gramPolynomial_nonneg (G i) r
  have h4 : 0≤∑ e,η i e*flow e := Finset.sum_nonneg (fun e _ => mul_nonneg (hη i e) (hflow e))
  unfold certificateRemainder
  linarith only [h1,h2,h3,h4]

theorem global_quadratic_certificate_rigidity
    (X t r scale flow : Fin 4 → ℝ) (slope η : Fin 4 → Fin 4 → ℝ)
    (G N : Fin 4 → Fin 4 → Fin 4 → ℝ) (ω : ℝ) (zero : Fin 4)
    (ht : ∀ i,0≤t i) (hnorm : (∑ i,X i*t i)=1)
    (hr : ∀ v,0≤r v) (hrsum : (∑ v,r v)=1)
    (hscale : ∀ v,(1/2:ℝ)≤scale v)
    (hη : ∀ i e,0≤η i e) (hN : ∀ i v w,0≤N i v w) (hflow : ∀ e,0≤flow e)
    (hc : ∀ v,0≤scale v*ω+∑ i,slope v i*t i)
    (hid : ∀ i,(∑ v,r v*slope v i)+(∑ v,r v*scale v)*X i+
      (∑ e,η i e*flow e)+gramPolynomial (G i) r+nonnegativePolynomial (N i) r=0)
    (hω : ω≤1) (hstrict : ∀ i v,v≠2 → 0<N i v v) (hzero : 0<N zero 2 2) :
    ω=1 ∧ r 2=1 ∧ t zero=0 := by
  have hw : 1≤ω := global_quadratic_certificate_bound X t r scale flow slope η G N ω 1
    ht hnorm hr hrsum hscale hη hN hflow hc (by intro i; simpa only [one_mul] using hid i)
  have hw1 : ω=1 := le_antisymm hω hw
  have hR := weighted_remainder_estimate X t r scale flow slope η G N ω hnorm hr hc hid
  rw [hw1,sub_self,mul_zero] at hR
  have hRn := certificateRemainder_nonneg flow r η G N hr hη hN hflow
  have hdiag (i v : Fin 4) : t i*(N i v v*r v*r v)≤0 := by
    have h1 := mul_le_mul_of_nonneg_left (remainder_diagonal_le flow r η G N hr hη hN hflow i v) (ht i)
    have h2 : t i*certificateRemainder flow r η G N i≤∑ j,t j*certificateRemainder flow r η G N j :=
      Finset.single_le_sum (fun j _ => mul_nonneg (ht j) (hRn j)) (Finset.mem_univ i)
    exact h1.trans (h2.trans hR)
  obtain ⟨i,hi⟩ : ∃ i,0<t i := by
    by_contra h
    push_neg at h
    have hz : ∀ i,t i=0 := fun i => le_antisymm (h i) (ht i)
    simp only [hz,mul_zero,Finset.sum_const_zero] at hnorm
    norm_num at hnorm
  have hrv (v : Fin 4) (hv : v≠2) : r v=0 := by
    by_contra hne
    have hp : 0<r v := lt_of_le_of_ne (hr v) (Ne.symm hne)
    have hpos : 0<t i*(N i v v*r v*r v) :=
      mul_pos hi (mul_pos (mul_pos (hstrict i v hv) hp) hp)
    linarith only [hpos,hdiag i v]
  have hr2 : r 2=1 := by
    have he : (∑ v,r v)=r 2 := Finset.sum_eq_single 2
      (fun v _ hv => hrv v hv) (by simp)
    linarith only [he,hrsum]
  refine ⟨hw1,hr2,?_⟩
  have hh := hdiag zero 2
  rw [hr2,mul_one,mul_one] at hh
  nlinarith only [hh,hzero,ht zero]

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.weighted_remainder_estimate
#print axioms KuramotoCore.QuarterKernel.global_quadratic_certificate_rigidity
