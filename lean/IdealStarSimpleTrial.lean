import IdealStar

namespace KuramotoCore.IdealStar

/-- A simple trial at the exceptional phase gives an explicit ideal-row margin.
The angle is folded into the first half-quadrant. No division by a local field
or by the radius is needed, and radius zero is permitted. -/
theorem simple_trial_margin (A B q M r c s : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hsc : s ≤ c) (hcs : c^2+s^2=1)
    (hA : r*c ≤ A) (hM : r*c ≤ M) (hq : q ≤ A+B) :
    (q-17*M/6)*s^2 ≤ A*c^2+B*s^2-r := by
  have hc : 0 ≤ c := le_trans hs hsc
  have hsq : s^2 ≤ c^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hsc) (add_nonneg hc hs)]
  have hc2 : (1/2 : ℝ) ≤ c^2 := by linarith only [hcs,hsq]
  have hc7 : (7/10 : ℝ) ≤ c := by nlinarith only [hc,hc2]
  have hc1 : c ≤ 1 := by nlinarith only [hcs,sq_nonneg s,hc]
  have hprod := mul_nonneg (sub_nonneg.mpr hc1)
    (show 0 ≤ 5*c*(1+c)-6 by nlinarith only [hc7,hc2])
  have hunit := congrArg (fun z : ℝ => 5*c*z) hcs
  dsimp only at hunit
  have hone : 6*(1-c) ≤ 5*c*s^2 := by nlinarith only [hprod,hunit]
  have hmul := mul_le_mul_of_nonneg_left hone hr
  have hcap := mul_le_mul_of_nonneg_right hM (sq_nonneg s)
  have h1 := mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hsq)
  have h2 := mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg s)
  have hid : A*c^2+B*s^2-r =
      (A-r*c)*(c^2-s^2)+(A+B-q)*s^2+q*s^2-r*(1-c+2*c*s^2) := by
    have hh := congrArg (fun z : ℝ => r*c*z) hcs
    dsimp only at hh
    nlinarith only [hh]
  nlinarith only [hid,h1,h2,hmul,hcap]

/-- A deliberately loose numerical margin for a near-three-quarter proof. -/
theorem simple_trial_margin_three_hundredths (A B q M r c s : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hsc : s ≤ c) (hcs : c^2+s^2=1)
    (hA : r*c ≤ A) (hM : r*c ≤ M) (hq : q ≤ A+B)
    (hMq : M ≤ 251/1000) (hqq : 748/1000 ≤ q) :
    (3/100 : ℝ)*s^2 ≤ A*c^2+B*s^2-r := by
  have hmargin := simple_trial_margin A B q M r c s hr hs hsc hcs hA hM hq
  have hk : (3/100 : ℝ) ≤ q-17*M/6 := by linarith only [hMq,hqq]
  exact le_trans (mul_le_mul_of_nonneg_right hk (sq_nonneg s)) hmargin

end KuramotoCore.IdealStar

#print axioms KuramotoCore.IdealStar.simple_trial_margin
#print axioms KuramotoCore.IdealStar.simple_trial_margin_three_hundredths
