import WeakTangentCone

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.WeakTangent

theorem shift_sum_bound (m : Fin 4→ℝ) (hs : (∑i,m i)=3+d) :
    shift m≤|delta m 0|+|delta m 2|+|delta m 1-delta m 3| := by
  have h0 := abs_le.mp (le_refl |delta m 0|)
  have h2 := abs_le.mp (le_refl |delta m 2|)
  have hr := abs_le.mp (le_refl |delta m 1-delta m 3|)
  have hh := delta_sum m hs
  apply shift_le
  intro i
  rw [abs_le]
  fin_cases i
  · change _≤delta m 0 ∧ delta m 0≤_
    constructor <;> linarith only [h0.1,h0.2,h2.1,h2.2,hr.1,hr.2]
  · change _≤delta m 1 ∧ delta m 1≤_
    constructor <;> linarith only [hh,h0.1,h0.2,h2.1,h2.2,hr.1,hr.2]
  · change _≤delta m 2 ∧ delta m 2≤_
    constructor <;> linarith only [h0.1,h0.2,h2.1,h2.2,hr.1,hr.2]
  · change _≤delta m 3 ∧ delta m 3≤_
    constructor <;> linarith only [hh,h0.1,h0.2,h2.1,h2.2,hr.1,hr.2]

theorem directional_gain (x t r h E : ℝ) (hE : 0≤E) (hr : 0≤r)
    (hs : h≤|x|+|t|+r)
    (h₁ : (3*d-1)*x+d*r≤(2-d)*t+50*E)
    (h₂ : x+(4*d-1)*r≤3*t+50*E) :
    H0*x+H2*t ≤ -(25/1000)*h+552*E := by
  rcases le_total 0 t with ht|ht
  · have hx : x≤(796/1000)*t-(55/100)*r+50*E := by
      apply le_of_mul_le_mul_left _ (by linarith only [d_box.1] : 0<3*d-1)
      have ha : 2-d≤(796/1000)*(3*d-1) := by linarith only [d_box.1]
      have hb : (55/100)*(3*d-1)≤d := by linarith only [d_box.2]
      have hc : 1≤3*d-1 := by linarith only [d_box.1]
      linarith only [h₁,mul_le_mul_of_nonneg_right ha ht,mul_le_mul_of_nonneg_right hb hr,
        mul_le_mul_of_nonneg_right hc hE]
    have hz := sub_nonneg.mpr hx
    have h0 : 10≤H0 := by linarith only [H0_box.1]
    have h1 : H0≤11 := by linarith only [H0_box.2]
    have h2 : H0*(796/1000)+H2≤-11/100 := by linarith only [H0_box.2,H2_box.2]
    have h3 : H0*x+H2*t≤-(11/100)*t-5*r-
        10*((796/1000)*t-(55/100)*r+50*E-x)+550*E := by
      linarith only [mul_le_mul_of_nonneg_right h0 hz,mul_le_mul_of_nonneg_right h2 ht,
        mul_le_mul_of_nonneg_right h0 hr,mul_le_mul_of_nonneg_right h1 hE,hr]
    rw [abs_of_nonneg ht] at hs
    rcases le_total 0 x with hxx|hxx
    · rw [abs_of_nonneg hxx] at hs
      linarith only [hs,h3,hz,ht,hr,hE]
    · rw [abs_of_nonpos hxx] at hs
      linarith only [hs,h3,hz,ht,hr,hE]
  · have hx : x≤3*t-r+50*E := by
      linarith only [h₂,mul_le_mul_of_nonneg_right
        (show 1≤4*d-1 by linarith only [d_box.1]) hr]
    have hz := sub_nonneg.mpr hx
    have h0 : 10≤H0 := by linarith only [H0_box.1]
    have h1 : H0≤11 := by linarith only [H0_box.2]
    have h2 : 22≤H0*3+H2 := by linarith only [H0_box.1,H2_box.1]
    have h3 : H0*x+H2*t≤22*t-5*r-10*(3*t-r+50*E-x)+550*E := by
      linarith only [mul_le_mul_of_nonneg_right h0 hz,mul_le_mul_of_nonpos_right h2 ht,
        mul_le_mul_of_nonneg_right h0 hr,mul_le_mul_of_nonneg_right h1 hE,hr]
    rw [abs_of_nonpos ht] at hs
    rcases le_total 0 x with hxx|hxx
    · rw [abs_of_nonneg hxx] at hs
      linarith only [hs,h3,hz,ht,hr,hE]
    · rw [abs_of_nonpos hxx] at hs
      linarith only [hs,h3,hz,ht,hr,hE]

theorem T_gain (m : Fin 4→ℝ) (J E : ℝ) (hE : 0≤E) (hs : (∑i,m i)=3+d)
    (hflow : ∀i,m i*(1+2*d-m i)/2≤J+6*E ∧ J≤m i*m (i+1)+4*E) :
    T m≤-(6/1000)*shift m+200*(E+(shift m)^2) := by
  have hR := add_nonneg hE (sq_nonneg (shift m))
  have hc := flow_cone m J E hE hs hflow
  have hp := directional_gain _ _ _ _ _ hR (abs_nonneg _) (shift_sum_bound m hs) hc.1 hc.2
  rw [← T_identity m hs] at hp
  apply le_of_mul_le_mul_left _ (by positivity : 0<w^2+2)
  linarith only [hp,mul_le_mul_of_nonneg_right w_sq.1 hR,
    mul_le_mul_of_nonneg_right w_sq.2 (shift_nonneg m),hR,shift_nonneg m]

end KuramotoCore.QuarterKernel.WeakTangent

#print axioms KuramotoCore.QuarterKernel.WeakTangent.T_gain
