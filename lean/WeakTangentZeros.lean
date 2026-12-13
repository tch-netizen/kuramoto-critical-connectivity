import WeakTangentLimits

namespace KuramotoCore.QuarterKernel.WeakTangent
open RationalInterval

theorem Gw_box : 1848724/1000000≤G/w ∧ G/w≤1848728/1000000 := by
  rw [le_div_iff₀ w_pos,div_le_iff₀ w_pos]
  constructor <;> linarith only [w_box.1,w_box.2,G_box.1,G_box.2]

theorem price0_box : 4650060/1000000≤price0 ∧ price0≤4650065/1000000 := by
  unfold price0 g0
  constructor <;> linarith only [K0_box.1,K0_box.2,Gw_box.1,Gw_box.2]

theorem price1_box : 5983318/1000000≤price1 ∧ price1≤5983331/1000000 := by
  have hm : 3614592/1000000≤G*w ∧ G*w≤3614599/1000000 := by
    apply mul_bounds G_box w_box <;> norm_num
  unfold price1
  constructor <;> linarith only [g1_box.1,g1_box.2,hm.1,hm.2]

theorem basePrice_bound (i : Fin 4) : 9/2≤basePrice i ∧ basePrice i≤11 := by
  have h0 : 9/2≤price0 ∧ price0≤11 := by constructor <;> linarith only [price0_box.1,price0_box.2]
  have h1 : 9/2≤price1 ∧ price1≤11 := by constructor <;> linarith only [price1_box.1,price1_box.2]
  fin_cases i
  · exact h0
  · exact h1
  · exact (show (9:ℝ)/2≤11 ∧ (11:ℝ)≤11 by norm_num)
  · exact h1

theorem critical_A_eq : criticalA=A*criticalB :=
  (div_mul_cancel₀ _ (ne_of_gt critical_weights.2.1)).symm

theorem critical_L_eq : criticalL=4*criticalB*G := by
  change 4*(criticalA*KC+criticalB*K0-criticalB*K1)=_
  rw [critical_A_eq]
  unfold G g0 g1
  ring

theorem central_zero : a 0-4*g0+price0*(2*c)=0 := by
  have he := critical_coefficient_zero
  unfold criticalLambda criticalBeta at he
  rw [critical_L_eq,critical_A_eq] at he
  change criticalB*K0^2+(4*criticalB*G*w/2)/w^2-
    (4*criticalB*K0+4*criticalB*G/(2*w))*d=-(A*criticalB+criticalB) at he
  have hw := w_pos
  field_simp at he
  change P+(A*0^2+K0^2)-4*K0+(2*K0+G/w)*(2*c)=0
  unfold P c
  apply mul_left_cancel₀ (ne_of_gt critical_weights.2.1)
  field_simp
  apply mul_left_cancel₀ (ne_of_gt (sq_pos_of_pos hw))
  linarith only [he]

theorem face_zero : a 1-2*(g1+g1p*d)+price1*c=0 := by
  have he := critical_coefficient_one
  unfold criticalLambda at he
  rw [critical_L_eq,critical_A_eq] at he
  change A*criticalB*(2*KC^2-8*d*KC)+2*criticalB*K1^2+
    (4*criticalB*G*w/2)*(1-d)= -2*(A*criticalB+criticalB) at he
  change P+(A*(-KC)^2+(-K1)^2)-2*(g1+g1p*d)+price1*c=0
  unfold P c price1 g1 g1p
  apply mul_left_cancel₀ (ne_of_gt critical_weights.2.1)
  linarith only [he]

theorem baseCost_critical (i : Fin 4) (hi : i≠2) : baseCost mStar i=0 := by
  fin_cases i
  · change a 0*1-2*(g0*1+g0*1)+price0*(2-d-d)=0
    have h := central_zero
    unfold c at h
    linarith only [h]
  · change a 1*1-2*(g1p*d+g1*1)+price1*(2-d-1)=0
    have h := face_zero
    unfold c at h
    linarith only [h]
  · exact False.elim (hi rfl)
  · change a 3*1-2*(g1*1+g1p*d)+price1*(2-d-1)=0
    have h := face_zero
    unfold c at h
    linarith only [h,a3_eq]

theorem baseCost_small : baseCost mStar 2≤-122/100 := by
  change a 2*d-2*(K2*1+K2*1)+11*(2-d-1)≤-122/100
  linarith only [mul_le_mul_of_nonneg_right a2_box.2 d_pos.le,K2_box.1,d_box.1]

end KuramotoCore.QuarterKernel.WeakTangent

#print axioms KuramotoCore.QuarterKernel.WeakTangent.baseCost_critical
#print axioms KuramotoCore.QuarterKernel.WeakTangent.baseCost_small
