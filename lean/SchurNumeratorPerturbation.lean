import RegularizedRowPerturbation

namespace KuramotoCore.Round12.WeakStray

/-- Direct numerator comparison avoids inversion of the ideal radial field.
The actual denominator only needs an upper bound here. -/
theorem schur_numerator_error (a b C C0 X X0 Y Y0 d R D K N Eu Ed Ec : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hd0 : 0≤d) (hdD : d≤D)
    (_hK : 0≤K) (hN : 0≤N) (hEu : 0≤Eu) (hEd : 0≤Ed) (hEc : 0≤Ec)
    (hC0 : |C0|≤K) (hCC : |C-C0|≤Ec) (hdR : |d-R|≤Ed)
    (hX : |X|≤N) (hX0 : |X0|≤N) (hY : |Y|≤N) (hY0 : |Y0|≤N)
    (hXX : |X-X0|≤Eu) (hYY : |Y-Y0|≤Eu) :
    d*C-a*X^2-b*Y^2≤R*C0-a*X0^2-b*Y0^2+
      D*Ec+K*Ed+2*N*(a+b)*Eu := by
  have hc := mul_le_mul_of_nonneg_left (abs_le.mp hCC).2 hd0
  have hdc := mul_le_mul_of_nonneg_right hdD hEc
  have hdr : (d-R)*C0≤K*Ed := by
    calc
      _ ≤ |(d-R)*C0| := le_abs_self _
      _ = |d-R| * |C0| := abs_mul _ _
      _ ≤ Ed*K := mul_le_mul hdR hC0 (abs_nonneg _) hEd
      _ = _ := by ring
  have hx := (abs_le.mp (square_difference_bound X X0 N Eu hN hEu hX hX0 hXX)).1
  have hy := (abs_le.mp (square_difference_bound Y Y0 N Eu hN hEu hY hY0 hYY)).1
  have hax := mul_le_mul_of_nonneg_left hx ha
  have hby := mul_le_mul_of_nonneg_left hy hb
  nlinarith only [hc,hdc,hdr,hax,hby]

/-- A negative Schur numerator gives a uniform negative cost from an upper
denominator bound. No positive lower bound uniform across rows is needed. -/
theorem negative_numerator_cost (a b C X Y d D margin : ℝ)
    (hd : 0<d) (hdD : d≤D) (hm : 0≤margin)
    (hnum : d*C-a*X^2-b*Y^2≤-margin) :
    rowCost a b C X Y d≤-margin/D := by
  have heq : rowCost a b C X Y d=(d*C-a*X^2-b*Y^2)/d := by
    unfold rowCost
    field_simp
    ring
  rw [heq]
  calc
    _ ≤ -margin/d := div_le_div_of_nonneg_right hnum hd.le
    _ ≤ -margin/D := by
      simpa only [neg_div] using neg_le_neg (div_le_div_of_nonneg_left hm hd hdD)

theorem perturbed_negative_cost (a b C C0 X X0 Y Y0 d R D K N Eu Ed Ec margin : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hd : 0<d) (hdD : d≤D)
    (hK : 0≤K) (hN : 0≤N) (hEu : 0≤Eu) (hEd : 0≤Ed) (hEc : 0≤Ec)
    (hC0 : |C0|≤K) (hCC : |C-C0|≤Ec) (hdR : |d-R|≤Ed)
    (hX : |X|≤N) (hX0 : |X0|≤N) (hY : |Y|≤N) (hY0 : |Y0|≤N)
    (hXX : |X-X0|≤Eu) (hYY : |Y-Y0|≤Eu) (hm : 0≤margin)
    (hideal : R*C0-a*X0^2-b*Y0^2≤-margin)
    (herr : D*Ec+K*Ed+2*N*(a+b)*Eu≤margin/2) :
    rowCost a b C X Y d≤-(margin/2)/D := by
  have hh := schur_numerator_error a b C C0 X X0 Y Y0 d R D K N Eu Ed Ec
    ha hb hd.le hdD hK hN hEu hEd hEc hC0 hCC hdR hX hX0 hY hY0 hXX hYY
  exact negative_numerator_cost a b C X Y d D (margin/2) hd hdD (by positivity)
    (by linarith only [hh,hideal,herr])

end KuramotoCore.Round12.WeakStray

#print axioms KuramotoCore.Round12.WeakStray.schur_numerator_error
#print axioms KuramotoCore.Round12.WeakStray.perturbed_negative_cost
