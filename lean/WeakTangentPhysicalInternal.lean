import WeakTangentPhysicalScalar

namespace KuramotoCore.QuarterKernel.WeakTangent

theorem cubic_sine (i : Fin 4) (x y : ℝ) :
    J i*(x^3-y^3)*Real.sin (x-y) ≤ 600*(x^4+y^4) := by
  have hp : (|x|^3+|y|^3)*(|x|+|y|) ≤ 2*(x^4+y^4) := by
    have hh := mul_nonneg (sq_nonneg (|x|-|y|))
      (show 0 ≤ |x|^2+|x| * |y|+|y|^2 by positivity)
    have hx : |x|^4=x^4 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,pow_mul]
    have hy : |y|^4=y^4 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,pow_mul]
    linarith only [hh,hx,hy]
  have h1 := abs_sub (x^3) (y^3)
  rw [abs_pow,abs_pow] at h1
  have h2 := (Real.abs_sin_le_abs (x:=x-y)).trans (abs_sub x y)
  have hh := mul_le_mul (mul_le_mul (J_bound i) h1 (abs_nonneg _) (by norm_num))
    h2 (abs_nonneg _) (by positivity)
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul]
  linarith only [hp,hh,show 0 ≤ x^4+y^4 by positivity]

theorem internal_le (m : Fin 4→ℝ) (_hm : shift m ≤ 1/10^30)
    (i : Fin 4) (b x y : ℝ) (_hb : b ≤ 1/10^30) (hx : |x|≤b) (hy : |y|≤b) :
    Real.cos (x-y)*jumpSq i i x y + Real.sin (x-y)*(mult m i x-mult m i y) ≤
      (a i+720*shift m*b)*(x-y)^2 + 600*(x^4+y^4) := by
  have hcos := mul_le_mul_of_nonneg_right (Real.cos_le_one (x-y))
    (mul_nonneg (normK_bound i).1 (sq_nonneg (x-y)))
  have hs : |(x-y)*Real.sin (x-y)| ≤ (x-y)^2 := by
    rw [abs_mul]
    have hh := mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x:=x-y)) (abs_nonneg (x-y))
    rw [← sq,sq_abs] at hh
    exact hh
  have hP := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hs)
    (show 0≤P by linarith only [P_limits.1])
  have hL : ell m i*(x+y)*((x-y)*Real.sin (x-y)) ≤ 720*shift m*b*(x-y)^2 := by
    have hh : |x+y| ≤ 2*b := by linarith only [hx,hy,abs_add_le x y]
    have hb0 := (abs_nonneg x).trans hx
    have hm0 := shift_nonneg m
    have he := mul_le_mul (mul_le_mul (ell_bound m i) hh (abs_nonneg _) (by positivity))
      hs (abs_nonneg _) (by positivity)
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul]
    linarith only [he]
  rw [jumpSq_same]
  unfold mult a
  linarith only [hcos,hP,hL,cubic_sine i x y]

end KuramotoCore.QuarterKernel.WeakTangent

#print axioms KuramotoCore.QuarterKernel.WeakTangent.internal_le
