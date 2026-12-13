import StrayImbalancedControl

namespace KuramotoCore.IdealStar

def cycleStarForm (g0 g1 g2 g3 k0 k1 k2 k3 v0 v1 v2 v3 z : ℝ) : ℝ :=
  g0*(v0-v1)^2+g1*(v1-v2)^2+g2*(v2-v3)^2+g3*(v3-v0)^2+
    k0*(v0-z)^2+k1*(v1-z)^2+k2*(v2-z)^2+k3*(v3-z)^2

/-- The first opposite-quarter test cancels every zero-sum cycle correction.
This is a scalar leading-form identity; its hypotheses do not assert that an
arbitrary near-quarter finite graph admits this asymptotic expansion. -/
theorem cycle_star_schur_identity (g0 g1 g2 g3 W0 W1 W2 W3 c s r : ℝ)
    (hr : r ≠ 0) (hg : g0+g1+g2+g3=0)
    (hc : W0-W2=r*c) (hs : W1-W3=r*s) (hunit : c^2+s^2=1) :
    cycleStarForm g0 g1 g2 g3 (W0*c) (W1*s) (-W2*c) (-W3*s)
      0 1 0 (-1) ((W1+W3)*s/r) = s^2*(r^2-(W1+W3)^2)/r := by
  have hrad : W0*c+W1*s-W2*c-W3*s=r := by
    calc
      _ = (W0-W2)*c+(W1-W3)*s := by ring
      _ = r*(c^2+s^2) := by rw [hc,hs]; ring
      _ = r := by rw [hunit]; ring
  have hid (z : ℝ) :
      cycleStarForm g0 g1 g2 g3 (W0*c) (W1*s) (-W2*c) (-W3*s)
        0 1 0 (-1) z = r*z^2-2*(W1+W3)*s*z+r*s^2 := by
    unfold cycleStarForm
    calc
      _ = (g0+g1+g2+g3)+(W0*c+W1*s-W2*c-W3*s)*z^2-
          2*(W1+W3)*s*z+(W1-W3)*s := by ring
      _ = _ := by rw [hg,hrad,hs]; ring
  rw [hid]
  field_simp
  ring

theorem cycle_star_schur_negative (g0 g1 g2 g3 W0 W1 W2 W3 c s r : ℝ)
    (hr : 0 < r) (hspos : 0 < s) (hg : g0+g1+g2+g3=0)
    (hc : W0-W2=r*c) (hs : W1-W3=r*s) (hunit : c^2+s^2=1)
    (hB : r < W1+W3) :
    cycleStarForm g0 g1 g2 g3 (W0*c) (W1*s) (-W2*c) (-W3*s)
      0 1 0 (-1) ((W1+W3)*s/r) < 0 := by
  rw [cycle_star_schur_identity g0 g1 g2 g3 W0 W1 W2 W3 c s r hr.ne' hg hc hs hunit]
  apply div_neg_of_neg_of_pos _ hr
  apply mul_neg_of_pos_of_neg (sq_pos_of_pos hspos)
  nlinarith only [hr,hB]

theorem imbalanced_control_schur_negative (g0 g1 g2 g3 : ℝ)
    (hg : g0+g1+g2+g3=0) :
    let W0 : ℝ := 3/10
    let W1 : ℝ := 1/5
    let W2 : ℝ := 0
    let W3 : ℝ := 1/5-40/13333
    let c : ℝ := 39999/40001
    let s : ℝ := 400/40001
    let r : ℝ := 40001/133330
    cycleStarForm g0 g1 g2 g3 (W0*c) (W1*s) (-W2*c) (-W3*s)
      0 1 0 (-1) ((W1+W3)*s/r) < 0 := by
  dsimp only
  apply cycle_star_schur_negative
  all_goals first | exact hg | norm_num

/-- A coarse exact dual for one positive-radius exceptional row whose two
opposite-quarter Schur tests are separately nonnegative. This does not apply
rowwise to a mixture unless each row satisfies A<=r and B<=r. -/
theorem single_schur_row_degree_cap
    (X0 X1 X2 X3 W0 W1 W2 W3 c s r μ : ℝ)
    (hs : 0 ≤ s) (hsc : s ≤ c) (hunit : c^2+s^2=1)
    (hW2 : 0 ≤ W2)
    (hW0 : W0 ≤ X0) (hW1 : W1 ≤ X1)
    (hX : X0+X1+X2+X3=1)
    (h21 : μ ≤ X2+2*X1) (h23 : μ ≤ X2+2*X3) (h32 : μ ≤ X3+2*X2)
    (hc : W0-W2=r*c) (hss : W1-W3=r*s)
    (hA : W0+W2 ≤ r) (hB : W1+W3 ≤ r)
    (hdegree : μ ≤ W0+W1+W2+W3) : μ ≤ 11/16 := by
  by_cases hμ : μ ≤ 11/16
  · exact hμ
  have hμpos : 0 ≤ μ := by linarith only [hμ]
  have hcpos : 0 ≤ c := le_trans hs hsc
  have hc1 : c ≤ 1 := by nlinarith only [hunit,sq_nonneg s,hcpos]
  have hc23 : 2/3 ≤ c := by
    have hh := mul_nonneg (sub_nonneg.mpr hsc) (add_nonneg hcpos hs)
    nlinarith only [hh,hunit,hcpos]
  have hcap : X0 ≤ 1-μ := by linarith only [hX,h21,h23]
  have hpair : X0+X1 ≤ 1-2*μ/3 := by linarith only [hX,h23,h32]
  have hrc : r*c ≤ 1-μ := by linarith only [hc,hW2,hW0,hcap]
  by_cases hhigh : 5/6 ≤ c
  · have hd : μ ≤ 2*W0+r*(1-c) := by linarith only [hdegree,hB,hc]
    have hdc := mul_le_mul_of_nonneg_right hd hcpos
    have hcapc := mul_le_mul_of_nonneg_right (le_trans hW0 hcap) hcpos
    have hrcm := mul_le_mul_of_nonneg_right hrc (sub_nonneg.mpr hc1)
    have hineq : μ*(1+2*c) ≤ 1+c := by nlinarith only [hdc,hcapc,hrcm]
    have hh := mul_nonneg (show 0 ≤ 2*μ-1 by linarith only [hμ])
      (show 0 ≤ c-5/6 by linarith only [hhigh])
    nlinarith only [hineq,hh]
  · have hs12 : 1/2 ≤ s := by
      nlinarith only [hhigh,hunit,hcpos,hs]
    have hcs : 7/6 ≤ c+s := by linarith only [hc23,hs12]
    have hrμ : μ/2 ≤ r := by linarith only [hdegree,hA,hB]
    have hsum : μ+r*(c+s) ≤ 2*(X0+X1) := by
      linarith only [hdegree,hc,hss,hW0,hW1]
    have hmul := mul_le_mul_of_nonneg_right hrμ (add_nonneg hcpos hs)
    have hmul2 := mul_le_mul_of_nonneg_left hcs hμpos
    nlinarith only [hsum,hpair,hmul,hmul2]

end KuramotoCore.IdealStar

#print axioms KuramotoCore.IdealStar.cycle_star_schur_identity
#print axioms KuramotoCore.IdealStar.cycle_star_schur_negative
#print axioms KuramotoCore.IdealStar.imbalanced_control_schur_negative
#print axioms KuramotoCore.IdealStar.single_schur_row_degree_cap
