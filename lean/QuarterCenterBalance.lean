import QuarterCenter
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open scoped BigOperators Topology
open Filter

namespace KuramotoCore.QuarterCenter

variable {n : ℕ}

noncomputable def quarterAngle (q : Fin 4) : ℝ :=
  ![0, Real.pi / 2, Real.pi, Real.pi + Real.pi / 2] q

theorem quarterAngle_eq (q : Fin 4) : quarterAngle q = (q.val : ℝ) * Real.pi / 2 := by
  fin_cases q <;> norm_num [quarterAngle]
  ring

theorem cos_quarter_angle (x : ℝ) (q : Fin 4) :
    Real.cos (x - quarterAngle q) = ![Real.cos x, Real.sin x, -Real.cos x, -Real.sin x] q := by
  fin_cases q
  · simp [quarterAngle]
  · simp [quarterAngle, Real.cos_sub_pi_div_two]
  · simp [quarterAngle, Real.cos_sub_pi]
  · simp [quarterAngle, sub_add_eq_sub_sub, Real.cos_sub_pi_div_two, Real.sin_sub_pi]

theorem sin_quarter_angle (x : ℝ) (q : Fin 4) :
    Real.sin (x - quarterAngle q) = ![Real.sin x, -Real.cos x, -Real.sin x, Real.cos x] q := by
  fin_cases q
  · simp [quarterAngle]
  · simp [quarterAngle, Real.sin_sub_pi_div_two]
  · simp [quarterAngle, Real.sin_sub_pi]
  · simp [quarterAngle, sub_add_eq_sub_sub, Real.sin_sub_pi_div_two, Real.cos_sub_pi]

theorem cos_quarter_le_c (θ : Phase n) (φ : ℝ) (i : Fin n) (q : Fin 4) :
    Real.cos (θ i - φ - quarterAngle q) ≤ c θ φ i := by
  rw [cos_quarter_angle]
  fin_cases q
  · exact (le_abs_self _).trans (le_max_left _ _)
  · exact (le_abs_self _).trans (le_max_right _ _)
  · exact (neg_le_abs _).trans (le_max_left _ _)
  · exact (neg_le_abs _).trans (le_max_right _ _)

theorem exists_quarter_label (θ : Phase n) (φ : ℝ) (i : Fin n) :
    ∃ q : Fin 4, Real.cos (θ i - φ - quarterAngle q) = c θ φ i := by
  by_cases h : |Real.sin (θ i - φ)| ≤ |Real.cos (θ i - φ)|
  · rw [c, max_eq_left h]
    by_cases hc : 0 ≤ Real.cos (θ i - φ)
    · refine ⟨0, ?_⟩
      simp [cos_quarter_angle, abs_of_nonneg hc]
    · refine ⟨2, ?_⟩
      simp [cos_quarter_angle, abs_of_neg (lt_of_not_ge hc)]
  · rw [c, max_eq_right (le_of_not_ge h)]
    by_cases hs : 0 ≤ Real.sin (θ i - φ)
    · refine ⟨1, ?_⟩
      simp [cos_quarter_angle, abs_of_nonneg hs]
    · refine ⟨3, ?_⟩
      simp [cos_quarter_angle, abs_of_neg (lt_of_not_ge hs)]

noncomputable def quarterBranch (θ : Phase n) (q : Fin n → Fin 4) (φ : ℝ) : ℝ :=
  ∑ i, Real.cos (θ i - φ - quarterAngle (q i))

theorem quarterBranch_le_Y (θ : Phase n) (q : Fin n → Fin 4) (φ : ℝ) :
    quarterBranch θ q φ ≤ Y θ φ :=
  Finset.sum_le_sum (fun i _ => cos_quarter_le_c θ φ i (q i))

theorem quarterBranch_hasDerivAt (θ : Phase n) (q : Fin n → Fin 4) (φ : ℝ) :
    HasDerivAt (quarterBranch θ q)
      (∑ i, Real.sin (θ i - φ - quarterAngle (q i))) φ := by
  apply HasDerivAt.sum
  intro i hi
  convert (((hasDerivAt_const φ (θ i)).sub (hasDerivAt_id φ)).sub_const
    (quarterAngle (q i))).cos using 1
  simp

/-- Every smooth maximizing branch is balanced, independently of how ties are selected. -/
theorem selected_sum_sin_zero (θ : Phase n) (φ : ℝ) (q : Fin n → Fin 4)
    (hmax : ∀ ψ : ℝ, Y θ ψ ≤ Y θ φ)
    (hselected : ∀ i, Real.cos (θ i - φ - quarterAngle (q i)) = c θ φ i) :
    (∑ i, Real.sin (θ i - φ - quarterAngle (q i))) = 0 := by
  have heq : quarterBranch θ q φ = Y θ φ :=
    Finset.sum_congr rfl (fun i _ => hselected i)
  have hglobal (ψ : ℝ) : quarterBranch θ q ψ ≤ quarterBranch θ q φ := by
    rw [heq]
    exact (quarterBranch_le_Y θ q ψ).trans (hmax ψ)
  have hlocal : IsLocalMax (quarterBranch θ q) φ := Filter.Eventually.of_forall hglobal
  exact hlocal.hasDerivAt_eq_zero (quarterBranch_hasDerivAt θ q φ)

theorem exists_balanced_labels (θ : Phase n) (φ : ℝ)
    (hmax : ∀ ψ : ℝ, Y θ ψ ≤ Y θ φ) :
    ∃ q : Fin n → Fin 4,
      (∀ i, Real.cos (θ i - φ - quarterAngle (q i)) = c θ φ i) ∧
      (∑ i, Real.sin (θ i - φ - quarterAngle (q i))) = 0 := by
  classical
  choose q hq using exists_quarter_label θ φ
  exact ⟨q, hq, selected_sum_sin_zero θ φ q hmax hq⟩

theorem exists_balanced_center (θ : Phase n) :
    ∃ (φ : ℝ) (q : Fin n → Fin 4),
      (∀ ψ : ℝ, Y θ ψ ≤ Y θ φ) ∧
      (∀ i, Real.cos (θ i - φ - quarterAngle (q i)) = c θ φ i) ∧
      (∑ i, Real.sin (θ i - φ - quarterAngle (q i))) = 0 := by
  obtain ⟨φ, hφ⟩ := exists_maximizer θ
  obtain ⟨q, hq, hzero⟩ := exists_balanced_labels θ φ hφ
  exact ⟨φ, q, hφ, hq, hzero⟩

theorem selected_sine_unique (θ : Phase n) (φ : ℝ)
    (hmax : ∀ ψ : ℝ, Y θ ψ ≤ Y θ φ) (i : Fin n) (q r : Fin 4)
    (hq : Real.cos (θ i - φ - quarterAngle q) = c θ φ i)
    (hr : Real.cos (θ i - φ - quarterAngle r) = c θ φ i) :
    Real.sin (θ i - φ - quarterAngle q) = Real.sin (θ i - φ - quarterAngle r) := by
  classical
  choose k hk using exists_quarter_label θ φ
  have hselected (s : Fin 4)
      (hs : Real.cos (θ i - φ - quarterAngle s) = c θ φ i) (j : Fin n) :
      Real.cos (θ j - φ - quarterAngle (Function.update k i s j)) = c θ φ j := by
    by_cases hj : j = i
    · subst j; simpa using hs
    · simpa [Function.update_of_ne hj] using hk j
  have hqzero := selected_sum_sin_zero θ φ (Function.update k i q) hmax (hselected q hq)
  have hrzero := selected_sum_sin_zero θ φ (Function.update k i r) hmax (hselected r hr)
  have hdiff :
      (∑ j, (Real.sin (θ j - φ - quarterAngle (Function.update k i q j)) -
        Real.sin (θ j - φ - quarterAngle (Function.update k i r j)))) =
      Real.sin (θ i - φ - quarterAngle q) - Real.sin (θ i - φ - quarterAngle r) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      simp [Function.update_of_ne hji]
    · simp
  rw [Finset.sum_sub_distrib, hqzero, hrzero] at hdiff
  linarith

/-- A maximizing center has no phase on a quarter-sector boundary. -/
theorem no_boundary_at_maximizer (θ : Phase n) (φ : ℝ)
    (hmax : ∀ ψ : ℝ, Y θ ψ ≤ Y θ φ) (i : Fin n) :
    |Real.cos (θ i - φ)| ≠ |Real.sin (θ i - φ)| := by
  intro htie
  have hcos : |Real.cos (θ i - φ)| = c θ φ i := by
    unfold c
    rw [← htie, max_self]
  have hsin : |Real.sin (θ i - φ)| = c θ φ i := htie.symm.trans hcos
  have hunit := Real.sin_sq_add_cos_sq (θ i - φ)
  by_cases hc : 0 ≤ Real.cos (θ i - φ)
  · have hq : Real.cos (θ i - φ - quarterAngle 0) = c θ φ i := by
      simpa [cos_quarter_angle, abs_of_nonneg hc] using hcos
    by_cases hs : 0 ≤ Real.sin (θ i - φ)
    · have hr : Real.cos (θ i - φ - quarterAngle 1) = c θ φ i := by
        simpa [cos_quarter_angle, abs_of_nonneg hs] using hsin
      have h := selected_sine_unique θ φ hmax i 0 1 hq hr
      simp [sin_quarter_angle] at h
      have hc0 : Real.cos (θ i - φ) = 0 := by linarith
      have hs0 : Real.sin (θ i - φ) = 0 := by linarith
      simp [hc0, hs0] at hunit
    · have hr : Real.cos (θ i - φ - quarterAngle 3) = c θ φ i := by
        simpa [cos_quarter_angle, abs_of_neg (lt_of_not_ge hs)] using hsin
      have h := selected_sine_unique θ φ hmax i 0 3 hq hr
      simp [sin_quarter_angle] at h
      linarith
  · have hq : Real.cos (θ i - φ - quarterAngle 2) = c θ φ i := by
      simpa [cos_quarter_angle, abs_of_neg (lt_of_not_ge hc)] using hcos
    by_cases hs : 0 ≤ Real.sin (θ i - φ)
    · have hr : Real.cos (θ i - φ - quarterAngle 1) = c θ φ i := by
        simpa [cos_quarter_angle, abs_of_nonneg hs] using hsin
      have h := selected_sine_unique θ φ hmax i 2 1 hq hr
      simp [sin_quarter_angle] at h
      linarith
    · have hr : Real.cos (θ i - φ - quarterAngle 3) = c θ φ i := by
        simpa [cos_quarter_angle, abs_of_neg (lt_of_not_ge hs)] using hsin
      have h := selected_sine_unique θ φ hmax i 2 3 hq hr
      simp [sin_quarter_angle] at h
      linarith

end KuramotoCore.QuarterCenter

#print axioms KuramotoCore.QuarterCenter.selected_sum_sin_zero
#print axioms KuramotoCore.QuarterCenter.exists_balanced_center
#print axioms KuramotoCore.QuarterCenter.no_boundary_at_maximizer
