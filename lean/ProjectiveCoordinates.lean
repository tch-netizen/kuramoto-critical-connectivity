import QuarterCenterBalance
import QuarterVariance
import QuarterTrial

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.Projective

open QuarterCenter

def offset {n : ℕ} (θ : Phase n) (φ : ℝ) (j : Fin n → Fin 4) (i : Fin n) : ℝ :=
  θ i - φ - quarterAngle (j i)

def coordinate {n : ℕ} (θ : Phase n) (φ : ℝ) (j : Fin n → Fin 4) (i : Fin n) : ℝ :=
  Real.sin (offset θ φ j i) / c θ φ i

theorem coordinate_mul_cos {n : ℕ} (θ : Phase n) (φ : ℝ) (j : Fin n → Fin 4)
    (i : Fin n) :
    c θ φ i * coordinate θ φ j i = Real.sin (offset θ φ j i) := by
  unfold coordinate
  exact mul_div_cancel₀ _ (ne_of_gt (c_pos θ φ i))

theorem selected_coordinate_square {n : ℕ} (θ : Phase n) (φ : ℝ)
    (j : Fin n → Fin 4)
    (hselected : ∀ i, Real.cos (offset θ φ j i) = c θ φ i) (i : Fin n) :
    (c θ φ i)^2 * (1 + (coordinate θ φ j i)^2) = 1 := by
  have hunit := Real.sin_sq_add_cos_sq (offset θ φ j i)
  rw [hselected i, ← coordinate_mul_cos θ φ j i] at hunit
  nlinarith only [hunit]

theorem selected_coordinate_abs_le_one {n : ℕ} (θ : Phase n) (φ : ℝ)
    (j : Fin n → Fin 4)
    (hselected : ∀ i, Real.cos (offset θ φ j i) = c θ φ i) (i : Fin n) :
    |coordinate θ φ j i| ≤ 1 := by
  have hsq := selected_coordinate_square θ φ j hselected i
  have hc := c_sq_lower θ φ i
  have ha := sq_nonneg (coordinate θ φ j i)
  have hm := mul_nonneg (sub_nonneg.mpr hc) ha
  have hh : (coordinate θ φ j i)^2 ≤ 1 := by nlinarith only [hsq, hc, hm]
  exact (sq_le_one_iff_abs_le_one _).mp hh

theorem selected_radical_identity {n : ℕ} (θ : Phase n) (φ : ℝ)
    (j : Fin n → Fin 4)
    (hselected : ∀ i, Real.cos (offset θ φ j i) = c θ φ i) (i : Fin n) :
    Real.sqrt (1 + (coordinate θ φ j i)^2) = 1 / c θ φ i := by
  have hc := c_pos θ φ i
  have hsq := selected_coordinate_square θ φ j hselected i
  have hi : (1 / c θ φ i)^2 = 1 + (coordinate θ φ j i)^2 := by
    apply (mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hc)))
    field_simp
    nlinarith only [hsq]
  rw [← hi, Real.sqrt_sq (by positivity : 0 ≤ 1 / c θ φ i)]

theorem selected_variance_identity {n : ℕ} (θ : Phase n) (φ : ℝ)
    (j : Fin n → Fin 4)
    (hselected : ∀ i, Real.cos (offset θ φ j i) = c θ φ i) :
    (∑ i, c θ φ i * (coordinate θ φ j i)^2) = V θ φ := by
  unfold V
  apply Finset.sum_congr rfl
  intro i hi
  have hc := c_pos θ φ i
  have hsq := selected_coordinate_square θ φ j hselected i
  apply (mul_left_cancel₀ (ne_of_gt hc))
  field_simp
  nlinarith only [hsq]

theorem selected_balance_identity {n : ℕ} (θ : Phase n) (φ : ℝ)
    (j : Fin n → Fin 4)
    (hzero : (∑ i, Real.sin (offset θ φ j i)) = 0) :
    (∑ i, c θ φ i * coordinate θ φ j i) = 0 := by
  simp_rw [coordinate_mul_cos]
  exact hzero

theorem quarter_cos (j : Fin 4) :
    Real.cos (quarterAngle j) = QuarterTrial.cornerRe j := by
  fin_cases j <;> norm_num [quarterAngle, QuarterTrial.cornerRe, Real.cos_add]

theorem quarter_sin (j : Fin 4) :
    Real.sin (quarterAngle j) = QuarterTrial.cornerIm j := by
  fin_cases j <;> norm_num [quarterAngle, QuarterTrial.cornerIm, Real.sin_add]

theorem selected_phase_cos {n : ℕ} (θ : Phase n) (φ : ℝ)
    (j : Fin n → Fin 4)
    (hselected : ∀ i, Real.cos (offset θ φ j i) = c θ φ i) (i : Fin n) :
    Real.cos (θ i - φ) = c θ φ i *
      (QuarterTrial.cornerRe (j i) - QuarterTrial.cornerIm (j i) * coordinate θ φ j i) := by
  have he : θ i - φ = quarterAngle (j i) + offset θ φ j i := by unfold offset; ring
  rw [he, Real.cos_add, quarter_cos, quarter_sin, hselected i,
    ← coordinate_mul_cos θ φ j i]
  ring

theorem selected_phase_sin {n : ℕ} (θ : Phase n) (φ : ℝ)
    (j : Fin n → Fin 4)
    (hselected : ∀ i, Real.cos (offset θ φ j i) = c θ φ i) (i : Fin n) :
    Real.sin (θ i - φ) = c θ φ i *
      (QuarterTrial.cornerIm (j i) + QuarterTrial.cornerRe (j i) * coordinate θ φ j i) := by
  have he : θ i - φ = quarterAngle (j i) + offset θ φ j i := by unfold offset; ring
  rw [he, Real.sin_add, quarter_cos, quarter_sin, hselected i,
    ← coordinate_mul_cos θ φ j i]
  ring

/-- Actual maximizing quarter coordinates, with their weighted centering and variance.
The weights are the vertex cosines, not an arbitrary representing measure. -/
theorem exists_balanced_projective_coordinates {n : ℕ} (θ : Phase n) :
    ∃ (φ : ℝ) (j : Fin n → Fin 4),
      (∀ ψ, Y θ ψ ≤ Y θ φ) ∧
      (∀ i, Real.cos (offset θ φ j i) = c θ φ i) ∧
      (∀ i, |coordinate θ φ j i| ≤ 1) ∧
      (∀ i, Real.sqrt (1 + (coordinate θ φ j i)^2) = 1 / c θ φ i) ∧
      (∑ i, c θ φ i * coordinate θ φ j i) = 0 ∧
      (∑ i, c θ φ i * (coordinate θ φ j i)^2) = V θ φ := by
  obtain ⟨φ, j, hmax, hselected, hzero⟩ := exists_balanced_center θ
  refine ⟨φ, j, hmax, hselected, ?_, ?_, ?_, ?_⟩
  · exact selected_coordinate_abs_le_one θ φ j hselected
  · exact selected_radical_identity θ φ j hselected
  · exact selected_balance_identity θ φ j hzero
  · exact selected_variance_identity θ φ j hselected

end KuramotoCore.Round12.Projective

end

#print axioms KuramotoCore.Round12.Projective.exists_balanced_projective_coordinates
#print axioms KuramotoCore.Round12.Projective.selected_phase_cos
#print axioms KuramotoCore.Round12.Projective.selected_phase_sin
