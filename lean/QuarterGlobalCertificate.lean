import QuarterMomentMixture

open scoped BigOperators

namespace KuramotoCore.QuarterKernel

def baryField (V : Fin 4→Fin 4→ℝ) (r : Fin 4→ℝ) (i : Fin 4) : ℝ :=
  ∑ v,r v*V v i

def gramPolynomial (G : Fin 4→Fin 4→ℝ) (r : Fin 4→ℝ) : ℝ :=
  ∑ k,(∑ v,G v k*r v)^2

def nonnegativePolynomial (N : Fin 4→Fin 4→ℝ) (r : Fin 4→ℝ) : ℝ :=
  ∑ v,∑ w,N v w*r v*r w

theorem gramPolynomial_nonneg (G : Fin 4→Fin 4→ℝ) (r : Fin 4→ℝ) :
    0≤gramPolynomial G r := by
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem nonnegativePolynomial_nonneg (N : Fin 4→Fin 4→ℝ) (r : Fin 4→ℝ)
    (hN : ∀ v w,0≤N v w) (hr : ∀ v,0≤r v) :
    0≤nonnegativePolynomial N r := by
  exact Finset.sum_nonneg (fun v _ => Finset.sum_nonneg (fun w _ =>
    mul_nonneg (mul_nonneg (hN v w) (hr v)) (hr w)))

/-- A global barycentric certificate with actual common-flow inequalities.
No mesh or sampled mass points occur in this statement. -/
theorem global_quadratic_certificate_bound
    (X t r scale flow : Fin 4→ℝ) (slope η : Fin 4→Fin 4→ℝ)
    (G N : Fin 4→Fin 4→Fin 4→ℝ) (ω bound : ℝ)
    (ht : ∀ i,0≤t i) (hnorm : (∑ i,X i*t i)=1)
    (hr : ∀ v,0≤r v) (hrsum : (∑ v,r v)=1)
    (hscale : ∀ v,(1/2:ℝ)≤scale v)
    (hη : ∀ i e,0≤η i e) (hN : ∀ i v w,0≤N i v w)
    (hflow : ∀ e,0≤flow e)
    (hc : ∀ v,0≤scale v*ω+∑ i,slope v i*t i)
    (hid : ∀ i,(∑ v,r v*slope v i)+bound*(∑ v,r v*scale v)*X i+
      (∑ e,η i e*flow e)+gramPolynomial (G i) r+nonnegativePolynomial (N i) r=0) :
    bound≤ω := by
  have hs : 0<∑ v,r v*scale v := by
    have hh : (1/2:ℝ)≤∑ v,r v*scale v := by
      calc
        (1/2:ℝ)=(∑ v,r v)*(1/2) := by rw [hrsum]; ring
        _ = ∑ v,r v*(1/2) := by rw [Finset.sum_mul]
        _ ≤ ∑ v,r v*scale v := Finset.sum_le_sum
          (fun v _ => mul_le_mul_of_nonneg_left (hscale v) (hr v))
    linarith only [hh]
  apply mixed_linear_certificate_bound X t scale r slope ω bound ht hnorm hr hs hc
  intro i
  have h1 : 0≤∑ e,η i e*flow e := Finset.sum_nonneg
    (fun e _ => mul_nonneg (hη i e) (hflow e))
  have h2 := gramPolynomial_nonneg (G i) r
  have h3 := nonnegativePolynomial_nonneg (N i) r (hN i) hr
  have h := hid i
  linarith only [h,h1,h2,h3]

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.gramPolynomial_nonneg
#print axioms KuramotoCore.QuarterKernel.nonnegativePolynomial_nonneg
#print axioms KuramotoCore.QuarterKernel.global_quadratic_certificate_bound
