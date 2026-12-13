import TinyTrialDefs
import TrialRemainderSum

namespace KuramotoCore.Round12.TinyTrial

private theorem small_square (x : ℝ) (hx : |x| ≤ 1/50) : x^2 ≤ (1/2500:ℝ) := by
  have he := (sq_le_sq₀ (abs_nonneg x) (by norm_num : (0:ℝ) ≤ 1/50)).mpr hx
  norm_num only [sq_abs] at he
  norm_num at he
  exact he

private theorem arc_polynomial_bounds (x y : ℝ) (hx : |x| ≤ 1/50) (hy : |y| ≤ 1/50) :
    |x-y| ≤ 1/25 ∧ (x-y)^2 ≤ 1/625 ∧
    0 ≤ x^2+x*y+y^2 ∧ x^2+x*y+y^2 ≤ 3/2500 ∧
    x^4+y^4 ≤ (1/2500)*(x^2+y^2) ∧
    (x-y)^4 ≤ (2/625)*(x^2+y^2) := by
  have hx2 := small_square x hx
  have hy2 := small_square y hy
  have hv : |x-y| ≤ (1/25:ℝ) := (abs_sub x y).trans (by linarith)
  have hv2 : (x-y)^2 ≤ (1/625:ℝ) := by nlinarith [sq_abs (x-y),sq_nonneg (|x-y|-1/25)]
  have hS : (x-y)^2 ≤ 2*(x^2+y^2) := by nlinarith [sq_nonneg (x+y)]
  refine ⟨hv,hv2,?_,?_,?_,?_⟩
  · nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg (x+y)]
  · nlinarith [sq_nonneg (x-y)]
  · nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx2),
      mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hy2)]
  · nlinarith [mul_nonneg (sq_nonneg (x-y)) (sub_nonneg.mpr hv2)]

private theorem mul_sin_bounds (v : ℝ) (hv : |v| ≤ 1) :
    v^2-v^4/6 ≤ v*Real.sin v ∧ 0 ≤ v*Real.sin v ∧ v*Real.sin v ≤ v^2 := by
  have he := mul_le_mul_of_nonneg_left (abs_sin_sub_identity_le_cube v) (abs_nonneg v)
  have hab : |v| * (|v|^3/6)=v^4/6 := by
    calc
      _ = (|v|^2)^2/6 := by ring
      _ = _ := by rw [sq_abs]; ring
  rw [← abs_mul,hab] at he
  have hlo := (abs_le.mp he).1
  have hv2 : v^2 ≤ 1 := by
    have hh := (sq_le_sq₀ (abs_nonneg v) (by norm_num : (0:ℝ) ≤ 1)).mpr hv
    simpa only [sq_abs,one_pow] using hh
  have hfour := mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hv2)
  have hu := mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x:=v)) (abs_nonneg v)
  rw [← abs_mul,← pow_two,sq_abs] at hu
  have hu' := (le_abs_self (v*Real.sin v)).trans hu
  refine ⟨by nlinarith only [hlo],?_,hu'⟩
  nlinarith only [hlo,hfour,sq_nonneg v]

private theorem multiplier_sin_bounds (x y : ℝ) (hx : |x| ≤ 1/50) (hy : |y| ≤ 1/50) :
    0 ≤ (QuarterTrial.multiplier x-QuarterTrial.multiplier y)*Real.sin (x-y) ∧
    (QuarterTrial.multiplier x-QuarterTrial.multiplier y)*Real.sin (x-y) ≤ (x-y)^2 := by
  obtain ⟨hv,_,hC0,hC,_,_⟩ := arc_polynomial_bounds x y hx hy
  obtain ⟨_,hs0,hs⟩ := mul_sin_bounds (x-y) (by linarith)
  have hG : 0 ≤ 1-2*(x^2+x*y+y^2)/3 := by linarith
  rw [QuarterTrial.multiplier_difference]
  have hnon := mul_nonneg hG hs0
  have hup := mul_nonneg hC0 hs0
  constructor <;> nlinarith only [hnon,hup,hs]

theorem same_corrected_pair_upper (j : Fin 4) (x y : ℝ)
    (hx : |x| ≤ 1/50) (hy : |y| ≤ 1/50) :
    Real.cos (x-y)*QuarterTrial.pairSquare j j x y 1+
      2*(QuarterTrial.multiplier x-QuarterTrial.multiplier y)*Real.sin (x-y) ≤
      3*(x-y)^2+(1/50)*(x^2+y^2) := by
  obtain ⟨_,_,_,_,h4,_⟩ := arc_polynomial_bounds x y hx hy
  have hs := (multiplier_sin_bounds x y hx hy).2
  have hp : 0 ≤ QuarterTrial.pairSquare j j x y 1 := by
    unfold QuarterTrial.pairSquare
    positivity
  have hc := mul_le_mul_of_nonneg_right (Real.cos_le_one (x-y)) hp
  rw [QuarterTrial.same_pairSquare] at hc
  norm_num [QuarterTrial.correction] at hc
  have hxy := mul_nonneg (sq_nonneg x) (sq_nonneg y)
  rw [QuarterTrial.same_pairSquare]
  norm_num [QuarterTrial.correction]
  nlinarith only [hc,hs,h4,hxy,sq_nonneg x,sq_nonneg y]

theorem adjacent_corrected_pair_upper (j : Fin 4) (x y : ℝ)
    (hx : |x| ≤ 1/50) (hy : |y| ≤ 1/50) :
    Real.sin (x-y)*QuarterTrial.pairSquare j (j+1) x y 1-
      2*(QuarterTrial.multiplier x-QuarterTrial.multiplier y)*Real.cos (x-y) ≤
      -2*(x-y)^2+(1/50)*(x^2+y^2) := by
  obtain ⟨hv,hv2,hC0,hC,h4,hv4⟩ := arc_polynomial_bounds x y hx hy
  obtain ⟨hslow,hs0,hs⟩ := mul_sin_bounds (x-y) (by linarith)
  have hS : (x-y)^2 ≤ 2*(x^2+y^2) := by nlinarith [sq_nonneg (x+y)]
  have hCv : (x^2+x*y+y^2)*(x-y)^2 ≤ (3/1250)*(x^2+y^2) := by
    have hh := mul_le_mul_of_nonneg_right hC (sq_nonneg (x-y))
    nlinarith only [hh,hS]
  have hR := adjacentRemainder_bounded_arc x y (1/25) hv
  have hRu : adjacentRemainder x y ≤ (1/5000)*(x^2+y^2) := by
    have hh := le_abs_self (adjacentRemainder x y)
    nlinarith only [hh,hR,hv4,hCv,sq_nonneg x,sq_nonneg y]
  have hsin : Real.sin (x-y) ≤ (1/25:ℝ) :=
    (le_abs_self _).trans ((Real.abs_sin_le_abs (x:=x-y)).trans hv)
  have hquart := mul_le_mul_of_nonneg_left hsin (by positivity : 0 ≤ x^4+y^4)
  have hxy : 0 ≤ x*y+(x-y)^2/4 := by nlinarith [sq_nonneg (x+y)]
  have hxyprod := mul_nonneg hxy hs0
  have hvprod := mul_le_mul_of_nonneg_left hs (sq_nonneg (x-y))
  have he : Real.sin (x-y)*QuarterTrial.pairSquare j (j+1) x y 1-
      2*(QuarterTrial.multiplier x-QuarterTrial.multiplier y)*Real.cos (x-y) =
      -2*(x-y)*Real.sin (x-y)+(9/4)*(x^4+y^4)*Real.sin (x-y)-
        3*x*y*(x-y)*Real.sin (x-y)+adjacentRemainder x y/2 := by
    rw [QuarterTrial.adjacent_pairSquare]
    unfold adjacentRemainder QuarterTrial.multiplier QuarterTrial.correction
    ring
  rw [he]
  nlinarith only [hslow,hquart,hxyprod,hvprod,hRu,h4,hv4,sq_nonneg x,sq_nonneg y]

theorem opposite_corrected_pair_upper (j : Fin 4) (x y : ℝ)
    (hx : |x| ≤ 1/50) (hy : |y| ≤ 1/50) :
    -Real.cos (x-y)*QuarterTrial.pairSquare j (j+2) x y 1-
      2*(QuarterTrial.multiplier x-QuarterTrial.multiplier y)*Real.sin (x-y) ≤ -3 := by
  obtain ⟨_,hv2,_,_,_,_⟩ := arc_polynomial_bounds x y hx hy
  have hx2 := small_square x hx
  have hy2 := small_square y hy
  have hs := (multiplier_sin_bounds x y hx hy).1
  have hc : (9/10:ℝ) ≤ Real.cos (x-y) := by
    have he := Real.one_sub_sq_div_two_le_cos (x:=x-y)
    linarith only [he,hv2]
  have hp : (18/5:ℝ) ≤ QuarterTrial.pairSquare j (j+2) x y 1 := by
    rw [QuarterTrial.opposite_pairSquare]
    norm_num [QuarterTrial.correction]
    nlinarith [sq_nonneg (x+y)]
  have hm := mul_le_mul hc hp (by norm_num : (0:ℝ) ≤ 18/5) (by linarith : 0 ≤ Real.cos (x-y))
  nlinarith only [hm,hs]

end KuramotoCore.Round12.TinyTrial

#print axioms KuramotoCore.Round12.TinyTrial.same_corrected_pair_upper
#print axioms KuramotoCore.Round12.TinyTrial.adjacent_corrected_pair_upper
#print axioms KuramotoCore.Round12.TinyTrial.opposite_corrected_pair_upper
