import WeakTangentPhysicalScalar

namespace KuramotoCore.QuarterKernel.WeakTangent

theorem cross_error (t z p l u : ℝ) (ht : |t| ≤ z) (hz : z ≤ 1)
    (hp : |p| ≤ 3) (hl : |l| ≤ 15*z) (hu : |u| ≤ 2*z^2) :
    p*(Real.sin t - t*Real.cos t - t^3/3) +
      (Real.sin t-t)*l + (1-Real.cos t)*u ≤ 4*z^4 := by
  have hz0 := (abs_nonneg t).trans ht
  have hP : p*(Real.sin t - t*Real.cos t - t^3/3) ≤ z^4/2 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    have h1 : |Real.sin t-t*Real.cos t-t^3/3| ≤ z^4/30 := by
      apply (Round12.abs_sin_sub_mul_cos_sub_cube_le_fifth t).trans
      have h2 := pow_le_pow_left₀ (abs_nonneg t) ht 5
      have h3 := mul_le_mul_of_nonneg_left hz (show 0 ≤ z^4 by positivity)
      linarith only [h2,h3]
    have hh := mul_le_mul hp h1 (abs_nonneg _) (by norm_num)
    linarith only [hh,show 0 ≤ z^4 by positivity]
  have hL : (Real.sin t-t)*l ≤ 5/2*z^4 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    have h1 : |Real.sin t-t| ≤ z^3/6 := by
      apply (Round12.abs_sin_sub_identity_le_cube t).trans
      linarith only [pow_le_pow_left₀ (abs_nonneg t) ht 3]
    have hh := mul_le_mul h1 hl (abs_nonneg _) (by positivity)
    linarith only [hh]
  have hU : (1-Real.cos t)*u ≤ z^4 := by
    have h1 : 1-Real.cos t ≤ z^2/2 := by
      have he := pow_le_pow_left₀ (abs_nonneg t) ht 2
      rw [sq_abs] at he
      linarith only [he,Real.one_sub_sq_div_two_le_cos (x:=t)]
    have h2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hu)
      (sub_nonneg.mpr (Real.cos_le_one t))
    linarith only [h2,mul_le_mul_of_nonneg_right h1 (sq_nonneg z)]
  linarith only [hP,hL,hU]

theorem cross_le (m : Fin 4→ℝ) (hm : shift m ≤ 1/10^30)
    (i : Fin 4) (b x y : ℝ) (hb : b ≤ 1/10^30) (hx : |x|≤b) (hy : |y|≤b) :
    Real.sin (x-y)*jumpSq i (i+1) x y - Real.cos (x-y)*(mult m i x-mult m (i+1) y) ≤
      edgePoly m i x y + 1000*(x^4+y^4) := by
  have hz : |x|+|y|≤1 := by linarith only [size_sum x y b hb hx hy]
  have hp : |P| ≤ 3 := by
    rw [abs_le]
    constructor <;> linarith only [P_limits.1,P_limits.2]
  have hu : |(ell m i*x^2+J i*x^3)-(ell m (i+1)*y^2+J (i+1)*y^3)| ≤ 2*(|x|+|y|)^2 := by
    apply (abs_sub _ _).trans
    linarith only [mult_tail m hm i b x hb hx,mult_tail m hm (i+1) b y hb hy,
      mul_nonneg (abs_nonneg x) (abs_nonneg y),sq_abs x,sq_abs y]
  have he := cross_error _ _ _ _ _ (abs_sub x y) hz hp (cross_linear_bound i x y hz) hu
  rw [jumpSq_cross]
  unfold mult edgePoly cubic H
  linarith only [he,sum_fourth x y,show 0 ≤ x^4+y^4 by positivity]

end KuramotoCore.QuarterKernel.WeakTangent

#print axioms KuramotoCore.QuarterKernel.WeakTangent.cross_error
#print axioms KuramotoCore.QuarterKernel.WeakTangent.cross_le
