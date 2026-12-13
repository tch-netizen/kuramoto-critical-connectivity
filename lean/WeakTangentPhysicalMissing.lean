import WeakTangentPhysicalCubic
import WeakTangentDebt

namespace KuramotoCore.QuarterKernel.WeakTangent

theorem central_cubic_bound (x y : ℝ) :
    |cubic 0 x y| ≤ 1/2*(x+w*y)^2 + 160000*(x^4+y^4) := by
  have h1 : |pureCube 0*x^2| ≤ 60*x^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg x)]
    exact mul_le_mul_of_nonneg_right (pureCube_bound 0) (sq_nonneg _)
  have h2 : |mix12 0/w*x*y| ≤ 30*(x^2+y^2) := by
    have hc : |mix12 0|/w ≤ 30 :=
      (div_le_iff₀ w_pos).mpr (by linarith only [mix12_bound 0,w_box.1])
    rw [abs_mul,abs_mul,abs_div,abs_of_pos w_pos]
    have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
      (abs_nonneg x)) (abs_nonneg y)
    nlinarith only [he,sq_nonneg (|x|-|y|),sq_abs x,sq_abs y,sq_nonneg x,sq_nonneg y]
  have hh : |pureCube 0*x^2 + mix12 0/w*x*y| ≤ 400*(x^2+y^2) := by
    apply (abs_add_le _ _).trans
    linarith only [h1,h2,sq_nonneg x,sq_nonneg y]
  rw [central_factor,abs_mul]
  apply (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans
  nlinarith only [sq_nonneg (|x+w*y|-400*(x^2+y^2)),sq_abs (x+w*y),
      sq_nonneg (x^2-y^2)]

theorem small_face_cubic (i : Fin 4) (hi : i ≠ 0) (hj : i ≠ 3)
    (b x y : ℝ) (hb : b≤1/10^30) (hx : |x|≤b) (hy : |y|≤b) :
    |cubic i x y| ≤ 1/10*(x^2+y^2) := by
  have hh : i+1 ≠ 0 := by fin_cases i <;> first | exact (hi rfl).elim | exact (hj rfl).elim | decide
  rw [cubic_expansion,pureCube_zero hi,pureCube_zero hh,zero_mul,zero_mul,sub_zero,zero_add]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg x),
    abs_of_nonneg (sq_nonneg y)]
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_right (mix21_bound i) (sq_nonneg x))
    (hy.trans hb) (abs_nonneg y) (by positivity)
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul (mix12_bound i)
    (hx.trans hb) (abs_nonneg x) (by norm_num)) (sq_nonneg y)
  linarith only [h1,h2,sq_nonneg x,sq_nonneg y]

theorem missing_cubic (i : Fin 4) (b x y : ℝ) (hb : b≤1/10^30)
    (hx : |x|≤b) (hy : |y|≤b) :
    |cubic i x y| ≤ ((if i=0 ∨ i=3 then 13/10 else 1/5)-1/10)*missingDebt i x y +
      160000*(x^4+y^4) := by
  by_cases hi : i=0
  · subst i
    simp only [missingDebt,if_true,true_or]
    linarith only [central_cubic_bound x y,sq_nonneg (x+w*y)]
  by_cases hj : i=3
  · subst i
    rw [central_reflect,abs_neg]
    simp only [missingDebt,if_neg hi,if_true,or_true]
    linarith only [central_cubic_bound y x,sq_nonneg (y+w*x)]
  simp only [missingDebt,if_neg hi,if_neg hj,if_neg (not_or.mpr ⟨hi,hj⟩)]
  linarith only [small_face_cubic i hi hj b x y hb hx hy,
      show 0 ≤ x^4+y^4 by positivity]

end KuramotoCore.QuarterKernel.WeakTangent

#print axioms KuramotoCore.QuarterKernel.WeakTangent.central_cubic_bound
#print axioms KuramotoCore.QuarterKernel.WeakTangent.missing_cubic
