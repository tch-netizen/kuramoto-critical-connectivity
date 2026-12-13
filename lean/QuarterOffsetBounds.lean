import QuarterOffsets

open scoped BigOperators

namespace KuramotoCore.Round12.QuarterOffsets

theorem offset_square_le_sine (u : ℝ) (hu : |u| ≤ Real.pi/4) :
    u^2 ≤ (Real.pi^2/16)*(Real.sin (2*u))^2 := by
  have ha : |2*u| ≤ Real.pi/2 := by rw [abs_mul]; norm_num; linarith
  have hs := Real.mul_abs_le_abs_sin ha
  have hb : 4*|u| ≤ Real.pi*|Real.sin (2*u)| := by
    have ht := mul_le_mul_of_nonneg_left hs Real.pi_pos.le
    field_simp at ht
    simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at ht
    linarith
  have hsq := (sq_le_sq₀ (by positivity : 0 ≤ 4*|u|)
    (by positivity : 0 ≤ Real.pi*|Real.sin (2*u)|)).mpr hb
  simp only [mul_pow,sq_abs] at hsq
  nlinarith

theorem offset_square_sum_le {n : ℕ} (u : Phase n) (r : ℝ)
    (hu : ∀ a, |u a| ≤ Real.pi/4)
    (hsum : (∑ a, (Real.sin (2*u a))^2) = ((n : ℝ)-r)/2) :
    (∑ a, (u a)^2) ≤ (Real.pi^2/32)*((n : ℝ)-r) := by
  calc
    _ ≤ ∑ a, (Real.pi^2/16)*(Real.sin (2*u a))^2 :=
      Finset.sum_le_sum (fun a _ => offset_square_le_sine (u a) (hu a))
    _ = _ := by rw [← Finset.mul_sum,hsum]; ring

/-- On a short main-cluster arc, the cubic sine remainder gives a much
stronger conversion from fourth-harmonic energy to angular variance. -/
theorem main_offset_square_bound (u h : ℝ) (h0 : 0 ≤ h)
    (hh : |u| ≤ h) (hk : 0 ≤ 2-4*h^2/3) :
    (2-4*h^2/3)^2*u^2 ≤ (Real.sin (2*u))^2 := by
  have he := abs_sin_sub_identity_le_cube (2*u)
  have ht : |2*u| ≤ |Real.sin (2*u)-2*u|+|Real.sin (2*u)| := by
    calc
      _ = |-(Real.sin (2*u)-2*u)+Real.sin (2*u)| := by congr 1; ring
      _ ≤ _ := by
        simpa only [abs_neg] using
          abs_add (-(Real.sin (2*u)-2*u)) (Real.sin (2*u))
  have hc := mul_nonneg (abs_nonneg u) (mul_nonneg (sub_nonneg.mpr hh)
    (add_nonneg h0 (abs_nonneg u)))
  have hlinear : (2-4*h^2/3)*|u| ≤ |Real.sin (2*u)| := by
    simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at he ht
    nlinarith
  have hsq := (sq_le_sq₀ (mul_nonneg hk (abs_nonneg u))
    (abs_nonneg _)).mpr hlinear
  simpa only [mul_pow,sq_abs] using hsq

private theorem abs_sin_abs (x : ℝ) : |Real.sin (|x|)| = |Real.sin x| := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg (lt_of_not_ge hx),Real.sin_neg,abs_neg]

theorem stray_sine_square_lower (u h : ℝ) (h0 : 0 ≤ h)
    (hh : h ≤ |u|) (hu : |u| ≤ Real.pi/4) :
    (Real.sin (2*h))^2 ≤ (Real.sin (2*u))^2 := by
  have hm := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos] : -(Real.pi/2) ≤ 2*h)
    (by linarith : 2*|u| ≤ Real.pi/2) (by linarith : 2*h ≤ 2*|u|)
  have hs : 0 ≤ Real.sin (2*h) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith) (by linarith [Real.pi_pos])
  have huabs : |Real.sin (2*|u|)| = |Real.sin (2*u)| := by
    rw [show 2*|u|=|2*u| by rw [abs_mul]; norm_num]
    exact abs_sin_abs (2*u)
  have habs : Real.sin (2*h) ≤ |Real.sin (2*u)| := by
    rw [← huabs]
    exact hm.trans (le_abs_self _)
  have he := (sq_le_sq₀ hs (abs_nonneg _)).mpr habs
  simpa only [sq_abs] using he

/-- The number of vertices outside a chosen main arc is controlled by the
same fourth-harmonic defect. This includes empty main or stray sets. -/
theorem stray_card_bound {n : ℕ} (u : Phase n) (h : ℝ) (h0 : 0 ≤ h)
    (hu : ∀ a, |u a| ≤ Real.pi/4) :
    ((Finset.univ.filter (fun a => h < |u a|)).card : ℝ)*(Real.sin (2*h))^2 ≤
      ∑ a, (Real.sin (2*u a))^2 := by
  classical
  calc
    _ = ∑ a ∈ Finset.univ.filter (fun a => h < |u a|), (Real.sin (2*h))^2 := by simp
    _ ≤ ∑ a ∈ Finset.univ.filter (fun a => h < |u a|), (Real.sin (2*u a))^2 := by
      apply Finset.sum_le_sum
      intro a ha
      exact stray_sine_square_lower (u a) h h0 (Finset.mem_filter.mp ha).2.le (hu a)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun a _ _ => sq_nonneg _)

end KuramotoCore.Round12.QuarterOffsets

#print axioms KuramotoCore.Round12.QuarterOffsets.offset_square_sum_le
#print axioms KuramotoCore.Round12.QuarterOffsets.main_offset_square_bound
#print axioms KuramotoCore.Round12.QuarterOffsets.stray_card_bound
