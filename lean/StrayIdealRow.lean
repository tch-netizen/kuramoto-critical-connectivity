import IdealStarApproxTrial
import QuarterTrial

open scoped BigOperators

namespace KuramotoCore.Round12.StrayIdealRow

private theorem absolute_margin (A B q M r x y E : ℝ)
    (hr : 0 ≤ r) (hxy : x^2+y^2=1) (hE : 0 ≤ E)
    (hA : r*|x|-E ≤ A) (hB : r*|y|-E ≤ B)
    (hMx : r*|x| ≤ M+E) (hMy : r*|y| ≤ M+E) (hq : q ≤ A+B) :
    (q-17*M/6)*min (x^2) (y^2)-2*E ≤ A*x^2+B*y^2-r := by
  have habs : |x|^2+|y|^2=1 := by simpa only [sq_abs] using hxy
  by_cases h : |y| ≤ |x|
  · have hyx : y^2 ≤ x^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (add_nonneg (abs_nonneg x) (abs_nonneg y)),
        sq_abs x,sq_abs y]
    have hm := IdealStar.approximate_simple_trial_margin A B q M r |x| |y| E
      hr (abs_nonneg _) h habs hE hA hMx hq
    simpa only [sq_abs,min_eq_right hyx] using hm
  · have hxy' : x^2 ≤ y^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h))
        (add_nonneg (abs_nonneg x) (abs_nonneg y)),sq_abs x,sq_abs y]
    have hm := IdealStar.approximate_simple_trial_margin B A q M r |y| |x| E
      hr (abs_nonneg _) (le_of_not_ge h) (by linarith only [habs]) hE hB hMy
      (by linarith only [hq])
    simp only [sq_abs] at hm
    rw [min_eq_left hxy']
    linarith only [hm]

private theorem abs_difference_bounds (u v M : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huM : u ≤ M) (hvM : v ≤ M) :
    |u-v| ≤ u+v ∧ |u-v| ≤ M := by
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

/-- Signed-coordinate exceptional-row estimate. It assumes only a small torque
error; the radial field may have either sign or vanish. -/
theorem signed_row_margin (W : Fin 4 → ℝ) (N x y E : ℝ)
    (hN : 0 ≤ N) (hxy : x^2+y^2=1) (hE : 0 ≤ E)
    (hW0 : ∀ j, 0 ≤ W j) (hWM : ∀ j, W j ≤ (251/1000)*N)
    (hdeg : (748/1000)*N ≤ ∑ j, W j)
    (hT : |y*(W 0-W 2)-x*(W 1-W 3)| ≤ E) :
    (3/100)*N*min (x^2) (y^2)-2*E ≤
      (W 0+W 2)*x^2+(W 1+W 3)*y^2-
        (x*(W 0-W 2)+y*(W 1-W 3)) := by
  let A := W 0+W 2
  let B := W 1+W 3
  let R := x*(W 0-W 2)+y*(W 1-W 3)
  let T := y*(W 0-W 2)-x*(W 1-W 3)
  let M := (251/1000)*N
  let q := (748/1000)*N
  have hAB : q ≤ A+B := by
    norm_num [Fin.sum_univ_succ] at hdeg
    change (187/250)*N ≤ W 0+(W 1+(W 2+W 3)) at hdeg
    dsimp [q,A,B]
    linarith only [hdeg]
  have hA0 : 0 ≤ A := add_nonneg (hW0 0) (hW0 2)
  have hB0 : 0 ≤ B := add_nonneg (hW0 1) (hW0 3)
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hx1 : |x| ≤ 1 := by nlinarith only [hxy,sq_nonneg y,sq_abs x,abs_nonneg x]
  have hy1 : |y| ≤ 1 := by nlinarith only [hxy,sq_nonneg x,sq_abs y,abs_nonneg y]
  have hlow : (3/100)*N ≤ q-17*M/6 := by dsimp [q,M]; nlinarith only [hN]
  have hmin0 : 0 ≤ min (x^2) (y^2) := le_min (sq_nonneg _) (sq_nonneg _)
  have hcompare := mul_le_mul_of_nonneg_right hlow hmin0
  change (3/100)*N*min (x^2) (y^2)-2*E ≤ A*x^2+B*y^2-R
  by_cases hR : 0 ≤ R
  · have hid0 : R*x = (W 0-W 2)-T*y := by
      have hh := congrArg (fun z : ℝ => z*(W 0-W 2)) hxy
      dsimp only at hh
      dsimp [R,T]
      nlinarith only [hh]
    have hid1 : R*y = (W 1-W 3)+T*x := by
      have hh := congrArg (fun z : ℝ => z*(W 1-W 3)) hxy
      dsimp only at hh
      dsimp [R,T]
      nlinarith only [hh]
    have hTx : |T*x| ≤ E := by
      rw [abs_mul]
      exact (mul_le_mul hT hx1 (abs_nonneg _) hE).trans (by simp)
    have hTy : |T*y| ≤ E := by
      rw [abs_mul]
      exact (mul_le_mul hT hy1 (abs_nonneg _) hE).trans (by simp)
    have hx : R*|x| ≤ |W 0-W 2|+E := by
      calc
        _ = |R*x| := by rw [abs_mul,abs_of_nonneg hR]
        _ = |(W 0-W 2)-T*y| := by rw [hid0]
        _ ≤ |W 0-W 2|+|T*y| := abs_sub _ _
        _ ≤ _ := add_le_add_left hTy _
    have hy : R*|y| ≤ |W 1-W 3|+E := by
      calc
        _ = |R*y| := by rw [abs_mul,abs_of_nonneg hR]
        _ = |(W 1-W 3)+T*x| := by rw [hid1]
        _ ≤ |W 1-W 3|+|T*x| := abs_add _ _
        _ ≤ _ := add_le_add_left hTx _
    have h0 := abs_difference_bounds (W 0) (W 2) M (hW0 0) (hW0 2) (hWM 0) (hWM 2)
    have h1 := abs_difference_bounds (W 1) (W 3) M (hW0 1) (hW0 3) (hWM 1) (hWM 3)
    have hm := absolute_margin A B q M R x y E hR hxy hE
      (by dsimp [A]; linarith only [hx,h0.1])
      (by dsimp [B]; linarith only [hy,h1.1])
      (by linarith only [hx,h0.2]) (by linarith only [hy,h1.2]) hAB
    linarith only [hm,hcompare]
  · have hm := absolute_margin A B q M 0 x y E (by norm_num) hxy hE
      (by nlinarith only [hA0,hE]) (by nlinarith only [hB0,hE])
      (by nlinarith only [hM0,hE]) (by nlinarith only [hM0,hE]) hAB
    have hR' : R < 0 := lt_of_not_ge hR
    calc
      _ ≤ (q-17*M/6)*min (x^2) (y^2)-2*E := sub_le_sub_right hcompare _
      _ ≤ A*x^2+B*y^2 := by simpa only [sub_zero] using hm
      _ ≤ A*x^2+B*y^2-R := by
        simpa only [sub_zero] using sub_le_sub_left hR'.le (A*x^2+B*y^2)

def idealCost (W : Fin 4 → ℝ) (x y : ℝ) : ℝ :=
  ∑ j, W j*(QuarterTrial.cornerRe j*x+QuarterTrial.cornerIm j*y)*
    ((x-QuarterTrial.cornerRe j)^2+(y-QuarterTrial.cornerIm j)^2)

theorem idealCost_identity (W : Fin 4 → ℝ) (x y : ℝ) (hxy : x^2+y^2=1) :
    idealCost W x y = 2*(x*(W 0-W 2)+y*(W 1-W 3)-
      ((W 0+W 2)*x^2+(W 1+W 3)*y^2)) := by
  have hh := congrArg (fun z : ℝ => z*(x*(W 0-W 2)+y*(W 1-W 3))) hxy
  dsimp only at hh
  norm_num [idealCost,Fin.sum_univ_succ,QuarterTrial.cornerRe,QuarterTrial.cornerIm]
  change W 0*x*((x-1)^2+y^2)+
    (W 1*y*(x^2+(y-1)^2)+(-(W 2*x*((x+1)^2+y^2))+
      -(W 3*y*(x^2+(y+1)^2)))) = _
  nlinarith only [hh]

theorem idealCost_le (W : Fin 4 → ℝ) (N x y E : ℝ)
    (hN : 0 ≤ N) (hxy : x^2+y^2=1) (hE : 0 ≤ E)
    (hW0 : ∀ j, 0 ≤ W j) (hWM : ∀ j, W j ≤ (251/1000)*N)
    (hdeg : (748/1000)*N ≤ ∑ j, W j)
    (hT : |y*(W 0-W 2)-x*(W 1-W 3)| ≤ E) :
    idealCost W x y ≤ -(6/100)*N*min (x^2) (y^2)+4*E := by
  rw [idealCost_identity W x y hxy]
  have hm := signed_row_margin W N x y E hN hxy hE hW0 hWM hdeg hT
  linarith only [hm]

end KuramotoCore.Round12.StrayIdealRow

#print axioms KuramotoCore.Round12.StrayIdealRow.signed_row_margin
#print axioms KuramotoCore.Round12.StrayIdealRow.idealCost_identity
#print axioms KuramotoCore.Round12.StrayIdealRow.idealCost_le
