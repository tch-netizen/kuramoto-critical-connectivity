import WeakTangentPhysicalCubic
import WeakTangentPrices
import TrialRemainders

namespace KuramotoCore.QuarterKernel.WeakTangent

theorem size_sum (x y b : ℝ) (hb : b ≤ 1/10^30) (hx : |x|≤b) (hy : |y|≤b) :
    |x|+|y| ≤ 1/100 := by
  linarith only [hb,hx,hy]

theorem sum_fourth (x y : ℝ) : (|x|+|y|)^4 ≤ 8*(x^4+y^4) := by
  have hh : (|x|+|y|)^2 ≤ 2*(x^2+y^2) := by
    nlinarith only [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
  have hsq := pow_le_pow_left₀ (sq_nonneg _) hh 2
  nlinarith only [hsq,sq_nonneg (x^2-y^2)]

theorem mult_tail (m : Fin 4→ℝ) (hm : shift m ≤ 1/10^30)
    (i : Fin 4) (b x : ℝ) (hb : b ≤ 1/10^30) (hx : |x|≤b) :
    |ell m i*x^2 + J i*x^3| ≤ 2*x^2 := by
  have hel : |ell m i| ≤ 1 := by linarith only [ell_bound m i,hm]
  have hJ : |J i| * |x| ≤ 1 := by
    have hh := mul_le_mul (J_bound i) (hx.trans hb) (abs_nonneg _) (by norm_num)
    linarith only [hh]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg x),pow_succ x 2,abs_mul,
    abs_of_nonneg (sq_nonneg x)]
  linarith only [mul_le_mul_of_nonneg_right hel (sq_nonneg x),
    mul_le_mul_of_nonneg_right hJ (sq_nonneg x)]

theorem mult_bound (m : Fin 4→ℝ) (hm : shift m ≤ 1/10^30)
    (i : Fin 4) (b x : ℝ) (hb : b ≤ 1/10^30) (hx : |x|≤b) :
    |mult m i x| ≤ 4*|x| := by
  have hp : 0 ≤ P := by linarith only [P_limits.1]
  rw [mult,add_assoc]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hp]
  have ht := mul_le_mul_of_nonneg_right (hx.trans hb) (abs_nonneg x)
  rw [← sq,sq_abs] at ht
  linarith only [mult_tail m hm i b x hb hx,ht,abs_nonneg x,
    mul_le_mul_of_nonneg_right P_limits.2 (abs_nonneg x)]

theorem jumpK_bound (i : Fin 4) (x y : ℝ) :
    |jumpK i x y| ≤ 9*(|x|+|y|)^2 := by
  have hp : 0 ≤ jumpK i x y := by
    unfold jumpK
    have := A_pos
    positivity
  have hxy : -(crossDot i*x*y) ≤ 9*|x| * |y| := by
    apply (neg_le_abs _).trans
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (crossDot_bound i) (abs_nonneg _)) (abs_nonneg _)
  rw [abs_of_nonneg hp,show jumpK i x y =
      normK i*x^2+normK (i+1)*y^2-2*crossDot i*x*y by
        unfold jumpK normK crossDot
        ring]
  linarith only [mul_le_mul_of_nonneg_right (normK_bound i).2 (sq_nonneg x),
    mul_le_mul_of_nonneg_right (normK_bound (i+1)).2 (sq_nonneg y),hxy,sq_abs x,sq_abs y]

theorem cross_linear_bound (i : Fin 4) (x y : ℝ) (hz : |x|+|y|≤1) :
    |-2*(gR i*x-gL (i+1)*y)+jumpK i x y| ≤ 15*(|x|+|y|) := by
  have ht : |gR i*x-gL (i+1)*y| ≤ 3*(|x|+|y|) := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    linarith only [mul_le_mul_of_nonneg_right (gR_bound i) (abs_nonneg x),
      mul_le_mul_of_nonneg_right (gL_bound (i+1)) (abs_nonneg y)]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [ht,jumpK_bound i x y,mul_le_mul_of_nonneg_left hz
    (add_nonneg (abs_nonneg x) (abs_nonneg y))]

end KuramotoCore.QuarterKernel.WeakTangent

#print axioms KuramotoCore.QuarterKernel.WeakTangent.mult_bound
#print axioms KuramotoCore.QuarterKernel.WeakTangent.cross_linear_bound
