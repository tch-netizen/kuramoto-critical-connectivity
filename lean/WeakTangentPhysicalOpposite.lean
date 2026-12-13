import WeakTangentPhysicalScalar

namespace KuramotoCore.QuarterKernel.WeakTangent

open QuarterSupport

theorem opposite_axes (i : Fin 4) :
    (quarterCos i-quarterCos (i+2))^2+(quarterSin i-quarterSin (i+2))^2=4 := by
  fin_cases i
  · change ((1:ℝ)- -1)^2+(0-0)^2=4
    norm_num
  · change ((0:ℝ)-0)^2+(1- -1)^2=4
    norm_num
  · change ((-1:ℝ)-1)^2+(0-0)^2=4
    norm_num
  · change ((0:ℝ)-0)^2+(-1-1)^2=4
    norm_num

theorem displaced_axis (p q r s x y : ℝ) (hz : |x|+|y| ≤ 1/100)
    (hr : |r|≤3) (hs : |s|≤3) :
    3/4*(p-q)^2-1/100 ≤ ((p+r*x)-(q+s*y))^2 := by
  have ht : |r*x-s*y| ≤ 3/100 := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    linarith only [hz,mul_le_mul_of_nonneg_right hr (abs_nonneg x),
      mul_le_mul_of_nonneg_right hs (abs_nonneg y)]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hsq
  linarith only [hsq,sq_nonneg ((p-q)+4*(r*x-s*y))]

theorem opposite_jump (i : Fin 4) (x y : ℝ) (hz : |x|+|y| ≤ 1/100) :
    29/10 ≤ jumpSq i (i+2) x y := by
  have hc := displaced_axis (quarterCos i) (quarterCos (i+2)) _ _ _ _ hz
    (kCos_bound i) (kCos_bound (i+2))
  have hs := displaced_axis (quarterSin i) (quarterSin (i+2)) _ _ _ _ hz
    (kSin_bound i) (kSin_bound (i+2))
  have ha := mul_le_mul_of_nonneg_right (show 1 ≤ A by linarith only [A_box.1])
    (sq_nonneg (trialC i x-trialC (i+2) y))
  unfold jumpSq trialC trialS
  unfold trialC at ha
  linarith only [hc,hs,ha,opposite_axes i]

theorem opposite_le (m : Fin 4→ℝ) (hm : shift m ≤ 1/10^30)
    (i : Fin 4) (b x y : ℝ) (hb : b ≤ 1/10^30) (hx : |x|≤b) (hy : |y|≤b) :
    -Real.cos (x-y)*jumpSq i (i+2) x y - Real.sin (x-y)*(mult m i x-mult m (i+2) y) ≤ -2 := by
  have hz := size_sum x y b hb hx hy
  have ht := (abs_sub x y).trans hz
  have hc : 99/100 ≤ Real.cos (x-y) := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at hh
    linarith only [hh,Real.one_sub_sq_div_two_le_cos (x:=x-y)]
  have hp := mul_le_mul hc (opposite_jump i x y hz) (by norm_num)
    (show 0 ≤ Real.cos (x-y) by linarith only [hc])
  have hf : |mult m i x-mult m (i+2) y| ≤ 4/100 := by
    apply (abs_sub _ _).trans
    linarith only [hz,mult_bound m hm i b x hb hx,mult_bound m hm (i+2) b y hb hy]
  have he := mul_le_mul ((Real.abs_sin_le_abs (x:=x-y)).trans ht)
    hf (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at he
  linarith only [hp,(abs_le.mp he).1]

end KuramotoCore.QuarterKernel.WeakTangent

#print axioms KuramotoCore.QuarterKernel.WeakTangent.opposite_le
