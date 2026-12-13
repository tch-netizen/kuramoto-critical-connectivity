import WeakTangentPrices

namespace KuramotoCore.QuarterKernel.WeakTangent

theorem central_adjustment (m : Fin 4→ℝ) :
    baseCost m 0-(faceShift m 1+faceShift m 3)/(2*w^2)*(2*c)=T m := by
  have hw := w_pos
  have hc := c_pos
  have h1 : c*faceShift m 1=T m-baseCost m 1 := mul_div_cancel₀ _ (ne_of_gt hc)
  have h3 : c*faceShift m 3=T m-baseCost m 3 := mul_div_cancel₀ _ (ne_of_gt hc)
  have hT : (w^2+2)*T m=w^2*baseCost m 0+baseCost m 1+baseCost m 3 :=
    mul_div_cancel₀ _ (by positivity)
  field_simp
  linarith only [h1,h3,hT]

theorem adjusted_center (m : Fin 4→ℝ) (i : Fin 4) (hi : i≠2) :
    baseCost m i+(price m i-basePrice i)*D mStar i=T m := by
  fin_cases i
  · change baseCost m 0+(price0-(faceShift m 1+faceShift m 3)/(2*w^2)-price0)*(2-d-d)=T m
    have hh := central_adjustment m
    unfold c at hh
    linarith only [hh]
  · change baseCost m 1+(price1+faceShift m 1-price1)*(2-d-1)=T m
    have hh : c*faceShift m 1=T m-baseCost m 1 := mul_div_cancel₀ _ (ne_of_gt c_pos)
    unfold c at hh
    linarith only [hh]
  · exact False.elim (hi rfl)
  · change baseCost m 3+(price1+faceShift m 3-price1)*(2-d-1)=T m
    have hh : c*faceShift m 3=T m-baseCost m 3 := mul_div_cancel₀ _ (ne_of_gt c_pos)
    unfold c at hh
    linarith only [hh]

theorem cost_linearization (m : Fin 4→ℝ) (i : Fin 4) :
    cost m i=baseCost m i+(price m i-basePrice i)*D mStar i-
      (price m i-basePrice i)*delta m (i+2)-
      ell m i*delta m (i+1)+ell m i*delta m (i+3) := by
  have he : ell m i*(mStar (i+1)-mStar (i+3))=0 := by
    by_cases hi : i=0
    · subst i
      change ell m 0*(1-1)=0
      ring
    · simp only [ell,if_neg hi,zero_mul]
  unfold cost baseCost D delta
  linarith only [he]

theorem adjusted_cost (m : Fin 4→ℝ) (i : Fin 4) (hi : i≠2) :
    cost m i≤T m+1080*(shift m)^2 := by
  have hx (v : ℝ) (hv : |v|≤360*shift m) (j : Fin 4) :
      |v*delta m j|≤360*(shift m)^2 := by
    rw [abs_mul,sq,← mul_assoc]
    exact mul_le_mul hv (delta_bound m j) (abs_nonneg _) ((abs_nonneg _).trans hv)
  have hd := abs_le.mp (hx _ (price_lipschitz m i) (i+2))
  have hl := abs_le.mp (hx _ (ell_bound m i) (i+1))
  have hr := abs_le.mp (hx _ (ell_bound m i) (i+3))
  rw [cost_linearization,adjusted_center m i hi]
  linarith only [hd.1,hl.1,hr.2]

end KuramotoCore.QuarterKernel.WeakTangent

#print axioms KuramotoCore.QuarterKernel.WeakTangent.adjusted_cost
