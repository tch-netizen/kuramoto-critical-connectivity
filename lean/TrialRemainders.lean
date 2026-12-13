import HessianSufficiency
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Set

namespace KuramotoCore.Round12

private theorem abs_le_power_of_derivative_bound
    (f f' : ℝ → ℝ) (k : ℕ) (c : ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf0 : f 0 = 0)
    (hb : ∀ x, 0 ≤ x → |f' x| ≤ c * (k+1 : ℕ) * x^k)
    (x : ℝ) (hx : 0 ≤ x) : |f x| ≤ c*x^(k+1) := by
  have hB (t : ℝ) : HasDerivAt (fun z : ℝ => c*z^(k+1))
      (c*(k+1 : ℕ)*t^k) t := by
    simpa only [Nat.add_sub_cancel, mul_assoc] using (hasDerivAt_pow (k+1) t).const_mul c
  have hbound := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (a := 0) (b := x)
    (fun y _ => (hf y).continuousAt.continuousWithinAt)
    (fun y _ => (hf y).hasDerivWithinAt)
    (B := fun t : ℝ => c*t^(k+1)) (by simp [hf0]) hB
    (fun y hy => by simpa only [Real.norm_eq_abs] using hb y hy.1)
  simpa only [Real.norm_eq_abs] using hbound (show x ∈ Icc 0 x from ⟨hx, le_rfl⟩)

theorem abs_sin_sub_identity_le_cube (x : ℝ) : |Real.sin x-x| ≤ |x|^3/6 := by
  have hp (t : ℝ) (ht : 0 ≤ t) : |Real.sin t-t| ≤ t^3/6 := by
    have hh := abs_le_power_of_derivative_bound (fun z => Real.sin z-z)
      (fun z => Real.cos z-1) 2 (1/6)
      (fun z => (Real.hasDerivAt_sin z).sub (hasDerivAt_id z)) (by simp)
      (by
        intro z hz
        rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one z))]
        have hc := Real.one_sub_sq_div_two_le_cos (x := z)
        norm_num
        linarith) t ht
    simpa [div_eq_mul_inv, mul_comm] using hh
  by_cases hx : 0 ≤ x
  · simpa [abs_of_nonneg hx] using hp x hx
  · have hh := hp (-x) (by linarith)
    rw [Real.sin_neg, neg_sub_neg, abs_sub_comm] at hh
    rw [abs_of_neg (lt_of_not_ge hx)]
    exact hh

theorem abs_sin_sub_mul_cos_le_cube (x : ℝ) :
    |Real.sin x-x*Real.cos x| ≤ |x|^3/3 := by
  have hp (t : ℝ) (ht : 0 ≤ t) : |Real.sin t-t*Real.cos t| ≤ t^3/3 := by
    have hd (z : ℝ) : HasDerivAt (fun t => Real.sin t-t*Real.cos t)
        (z*Real.sin z) z := by
      convert (Real.hasDerivAt_sin z).sub
        ((hasDerivAt_id z).mul (Real.hasDerivAt_cos z)) using 1; simp only [id_eq]; ring
    have hh := abs_le_power_of_derivative_bound (fun z => Real.sin z-z*Real.cos z)
      (fun z => z*Real.sin z) 2 (1/3) hd (by simp)
      (by
        intro z hz
        rw [abs_mul, abs_of_nonneg hz]
        have hs := mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := z)) hz
        rw [abs_of_nonneg hz] at hs
        norm_num
        nlinarith) t ht
    simpa [div_eq_mul_inv, mul_comm] using hh
  by_cases hx : 0 ≤ x
  · simpa [abs_of_nonneg hx] using hp x hx
  · have hh := hp (-x) (by linarith)
    rw [Real.sin_neg, Real.cos_neg,
      show -Real.sin x-(-x)*Real.cos x = -(Real.sin x-x*Real.cos x) by ring,
      abs_neg] at hh
    rw [abs_of_neg (lt_of_not_ge hx)]
    exact hh

theorem abs_sin_sub_mul_cos_sub_cube_le_fifth (x : ℝ) :
    |Real.sin x-x*Real.cos x-x^3/3| ≤ |x|^5/30 := by
  have hp (t : ℝ) (ht : 0 ≤ t) :
      |Real.sin t-t*Real.cos t-t^3/3| ≤ t^5/30 := by
    have hd (z : ℝ) : HasDerivAt (fun t => Real.sin t-t*Real.cos t-t^3/3)
        (z*(Real.sin z-z)) z := by
      convert ((Real.hasDerivAt_sin z).sub
        ((hasDerivAt_id z).mul (Real.hasDerivAt_cos z))).sub
          ((hasDerivAt_pow 3 z).div_const 3) using 1; simp only [id_eq]; ring
    have hh := abs_le_power_of_derivative_bound
      (fun z => Real.sin z-z*Real.cos z-z^3/3)
      (fun z => z*(Real.sin z-z)) 4 (1/30) hd (by simp)
      (by
        intro z hz
        rw [abs_mul, abs_of_nonneg hz]
        have hs := mul_le_mul_of_nonneg_left (abs_sin_sub_identity_le_cube z) hz
        rw [abs_of_nonneg hz] at hs
        norm_num
        nlinarith) t ht
    simpa [div_eq_mul_inv, mul_comm] using hh
  by_cases hx : 0 ≤ x
  · simpa [abs_of_nonneg hx] using hp x hx
  · have hh := hp (-x) (by linarith)
    rw [Real.sin_neg, Real.cos_neg,
      show -Real.sin x-(-x)*Real.cos x-(-x)^3/3 =
        -(Real.sin x-x*Real.cos x-x^3/3) by ring, abs_neg] at hh
    rw [abs_of_neg (lt_of_not_ge hx)]
    exact hh

/-- The fifth-order cancellation used by the near-square corrected trial.
The estimate is global in x,y, rather than restricted to a small box. -/
theorem trial_adjacent_remainder_bound (x y : ℝ) :
    |4*(1-x^2-y^2)*Real.sin (x-y)-
      4*((x-2*x^3/3)-(y-2*y^3/3))*Real.cos (x-y)| ≤
    (16/45 : ℝ)*|x-y|^5+(8/9 : ℝ)*(x^2+x*y+y^2)*|x-y|^3 := by
  let v := x-y
  let C := x^2+x*y+y^2
  have hC : 0 ≤ C := by dsimp [C]; nlinarith [sq_nonneg (x+y), sq_nonneg (x-y)]
  have hid : 4*(1-x^2-y^2)*Real.sin v-
      4*((x-2*x^3/3)-(y-2*y^3/3))*Real.cos v =
      4*((Real.sin v-v*Real.cos v-v^3/3)+
        (v^2/3)*(v-Real.sin v)-(2*C/3)*(Real.sin v-v*Real.cos v)) := by
    dsimp [v,C]
    ring
  rw [show x-y=v from rfl, hid, abs_mul, show |(4 : ℝ)|=4 by norm_num]
  have hsum := abs_sub ((Real.sin v-v*Real.cos v-v^3/3)+
    (v^2/3)*(v-Real.sin v)) ((2*C/3)*(Real.sin v-v*Real.cos v))
  have hadd := abs_add (Real.sin v-v*Real.cos v-v^3/3)
    ((v^2/3)*(v-Real.sin v))
  have h1 := abs_sin_sub_mul_cos_sub_cube_le_fifth v
  have h2 := mul_le_mul_of_nonneg_left (abs_sin_sub_identity_le_cube v)
    (show 0 ≤ v^2/3 by positivity)
  have h3 := mul_le_mul_of_nonneg_left (abs_sin_sub_mul_cos_le_cube v)
    (show 0 ≤ 2*C/3 by positivity)
  rw [abs_mul, abs_of_nonneg (show 0 ≤ v^2/3 by positivity), abs_sub_comm v] at hadd
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 2*C/3 by positivity)] at hsum
  have he : v^2*|v|^3=|v|^5 := by rw [← sq_abs v]; ring
  change _ ≤ (16/45 : ℝ)*|v|^5+(8/9 : ℝ)*C*|v|^3
  have habs := hsum.trans (add_le_add (hadd.trans (add_le_add h1 h2)) h3)
  calc
    _ ≤ 4*(|v|^5/30+(v^2/3)*(|v|^3/6)+(2*C/3)*(|v|^3/3)) :=
      mul_le_mul_of_nonneg_left habs (by norm_num)
    _ = _ := by
      have he2 : (v^2/3)*(|v|^3/6) = |v|^5/18 := by
        calc
          _ = (v^2*|v|^3)/18 := by ring
          _ = _ := by rw [he]
      rw [he2]
      ring

end KuramotoCore.Round12

#print axioms KuramotoCore.Round12.abs_sin_sub_identity_le_cube
#print axioms KuramotoCore.Round12.abs_sin_sub_mul_cos_le_cube
#print axioms KuramotoCore.Round12.abs_sin_sub_mul_cos_sub_cube_le_fifth
#print axioms KuramotoCore.Round12.trial_adjacent_remainder_bound
