import WeakTangentZeros

namespace KuramotoCore.QuarterKernel.WeakTangent

theorem baseCost_lipschitz (m : Fin 4→ℝ) (i : Fin 4) :
    |baseCost m i-baseCost mStar i|≤30*shift m := by
  have he : baseCost m i-baseCost mStar i =
      a i*delta m i-2*(gR i*delta m (i+1)+gL i*delta m (i+3))-basePrice i*delta m (i+2) := by
    unfold baseCost D delta
    ring
  have hc (r B : ℝ) (hr : |r|≤B) (j : Fin 4) :
      -(B*shift m)≤r*delta m j ∧ r*delta m j≤B*shift m := by
    apply abs_le.mp
    rw [abs_mul]
    exact mul_le_mul hr (delta_bound m j) (abs_nonneg _) ((abs_nonneg _).trans hr)
  have ha := hc (a i) 7 (abs_le.mpr ⟨by linarith only [(a_bound i).1],(a_bound i).2⟩) i
  have hp := hc (basePrice i) 11
    (abs_le.mpr ⟨by linarith only [(basePrice_bound i).1],(basePrice_bound i).2⟩) (i+2)
  have hr := hc (gR i) 3 (gR_bound i) (i+1)
  have hl := hc (gL i) 3 (gL_bound i) (i+3)
  rw [he,abs_le]
  constructor <;> linarith only [ha.1,ha.2,hp.1,hp.2,hr.1,hr.2,hl.1,hl.2]

theorem baseCost_bound (m : Fin 4→ℝ) (i : Fin 4) (hi : i≠2) :
    |baseCost m i|≤30*shift m := by
  simpa only [baseCost_critical i hi,sub_zero] using baseCost_lipschitz m i

theorem T_bound (m : Fin 4→ℝ) : |T m|≤30*shift m := by
  have h0 := abs_le.mp (baseCost_bound m 0 (by decide))
  have h1 := abs_le.mp (baseCost_bound m 1 (by decide))
  have h3 := abs_le.mp (baseCost_bound m 3 (by decide))
  have hw : 0<w^2+2 := by positivity
  unfold T
  rw [abs_le,le_div_iff₀ hw,div_le_iff₀ hw]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h0.1 (sq_nonneg w),h1.1,h3.1]
  · linarith only [mul_le_mul_of_nonneg_left h0.2 (sq_nonneg w),h1.2,h3.2]

theorem faceShift_bound (m : Fin 4→ℝ) (i : Fin 4) (hi : i≠2) :
    |faceShift m i|≤360*shift m := by
  have hx := (abs_sub (T m) (baseCost m i)).trans (add_le_add (T_bound m) (baseCost_bound m i hi))
  unfold faceShift
  rw [abs_div,abs_of_pos c_pos,div_le_iff₀ c_pos]
  linarith only [hx,mul_le_mul_of_nonneg_right c_box.1 (shift_nonneg m),shift_nonneg m]

theorem centralShift_bound (m : Fin 4→ℝ) (x y : ℝ)
    (hx : |x|≤360*shift m) (hy : |y|≤360*shift m) :
    |(x+y)/(2*w^2)|≤360*shift m := by
  have hp : 0<2*w^2 := by linarith only [w_sq.1]
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  linarith only [abs_add_le x y,hx,hy,mul_le_mul_of_nonneg_right w_sq.1 (shift_nonneg m)]

theorem ell_bound (m : Fin 4→ℝ) (i : Fin 4) : |ell m i|≤360*shift m := by
  unfold ell
  split
  · rw [sub_eq_add_neg]
    apply centralShift_bound m
    · exact faceShift_bound m 1 (by decide)
    · rw [abs_neg]
      exact faceShift_bound m 3 (by decide)
  · rw [abs_zero]
    exact mul_nonneg (by norm_num) (shift_nonneg m)

theorem price_lipschitz (m : Fin 4→ℝ) (i : Fin 4) :
    |price m i-basePrice i|≤360*shift m := by
  fin_cases i
  · change |price0-(faceShift m 1+faceShift m 3)/(2*w^2)-price0|≤_
    rw [sub_right_comm,sub_self,zero_sub,abs_neg]
    exact centralShift_bound m _ _ (faceShift_bound m 1 (by decide))
      (faceShift_bound m 3 (by decide))
  · change |price1+faceShift m 1-price1|≤_
    rw [add_sub_cancel_left]
    exact faceShift_bound m 1 (by decide)
  · change |(11:ℝ)-11|≤_
    rw [sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (shift_nonneg m)
  · change |price1+faceShift m 3-price1|≤_
    rw [add_sub_cancel_left]
    exact faceShift_bound m 3 (by decide)

theorem price_bound (m : Fin 4→ℝ) (hm : shift m≤1/10^30) (i : Fin 4) :
    4≤price m i ∧ price m i≤12 := by
  have hp := abs_le.mp (price_lipschitz m i)
  constructor <;> linarith only [hp.1,hp.2,(basePrice_bound i).1,(basePrice_bound i).2,hm]

end KuramotoCore.QuarterKernel.WeakTangent

#print axioms KuramotoCore.QuarterKernel.WeakTangent.ell_bound
#print axioms KuramotoCore.QuarterKernel.WeakTangent.price_bound
