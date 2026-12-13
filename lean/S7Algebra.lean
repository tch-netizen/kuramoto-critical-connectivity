import CriticalThreshold
import Mathlib.Topology.Order.IntermediateValue

namespace KuramotoCore.S7Algebra

/-- The explicit integer-coefficient polynomial from the S7 neutrality equations. -/
def polynomial (q : ℝ) : ℝ :=
  9*q^8 + 72*q^7 + 288*q^6 + 448*q^5 + 470*q^4 + 88*q^3 -
    208*q^2 - 128*q - 15

/-- The S7 limiting closed-degree expression; its input is not chosen here. -/
noncomputable def candidateValue (q : ℝ) : ℝ := (4 + 2*q)/(7+q)

theorem polynomial_continuous : Continuous polynomial := by
  unfold polynomial
  fun_prop

theorem scaled_polynomial_strict {q r : ℝ} (hq : 0 < q) (hqr : q < r) :
    0 < q^2 * polynomial r - r^2 * polynomial q := by
  have hr : 0 < r := lt_trans hq hqr
  have hid : q^2 * polynomial r - r^2 * polynomial q =
      (r-q) * (15*(q+r) + 128*q*r + q^2*r^2 *
        (88 + 470*(q+r) + 448*(q^2+q*r+r^2) +
          288*(q^3+q^2*r+q*r^2+r^3) +
          72*(q^4+q^3*r+q^2*r^2+q*r^3+r^4) +
          9*(q^5+q^4*r+q^3*r^2+q^2*r^3+q*r^4+r^5))) := by
    unfold polynomial
    ring
  rw [hid]
  have hd : 0 < r-q := sub_pos.mpr hqr
  positivity

theorem positive_root_unique {q r : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hPq : polynomial q = 0) (hPr : polynomial r = 0) : q = r := by
  rcases lt_trichotomy q r with h | h | h
  · have ht := scaled_polynomial_strict hq h
    simp [hPq, hPr] at ht
  · exact h
  · have ht := scaled_polynomial_strict hr h
    simp [hPq, hPr] at ht

theorem polynomial_lower_neg : polynomial (6505691669/10000000000 : ℝ) < 0 := by
  norm_num [polynomial]

theorem polynomial_upper_pos : 0 < polynomial (650569167/1000000000 : ℝ) := by
  norm_num [polynomial]

/-- Existence and uniqueness are proved directly, without a root-selection definition. -/
theorem exists_unique_root :
    ∃! q : ℝ, 0 < q ∧ q < 1 ∧ polynomial q = 0 := by
  have hl := polynomial_lower_neg
  have hu := polynomial_upper_pos
  obtain ⟨q, hq, hz⟩ := intermediate_value_Icc
    (show (6505691669/10000000000 : ℝ) ≤ 650569167/1000000000 by norm_num)
    polynomial_continuous.continuousOn ⟨hl.le, hu.le⟩
  refine ⟨q, ⟨by linarith [hq.1], by linarith [hq.2], hz⟩, ?_⟩
  intro r hr
  exact positive_root_unique hr.1 (by linarith [hq.1]) hr.2.2 hz

theorem root_rational_bounds {q : ℝ} (hq : 0 < q) (hz : polynomial q = 0) :
    (6505691669/10000000000 : ℝ) < q ∧ q < 650569167/1000000000 := by
  constructor
  · by_contra h
    have hle : q ≤ (6505691669/10000000000 : ℝ) := le_of_not_gt h
    rcases hle.eq_or_lt with he | ht
    · rw [he] at hz
      linarith [polynomial_lower_neg]
    · have hh := scaled_polynomial_strict hq ht
      rw [hz] at hh
      have hn := mul_neg_of_pos_of_neg (sq_pos_of_pos hq) polynomial_lower_neg
      linarith
  · by_contra h
    have hle : (650569167/1000000000 : ℝ) ≤ q := le_of_not_gt h
    rcases hle.eq_or_lt with he | ht
    · rw [← he] at hz
      linarith [polynomial_upper_pos]
    · have hh := scaled_polynomial_strict (by norm_num : (0:ℝ) < 650569167/1000000000) ht
      rw [hz] at hh
      have hn := mul_pos (sq_pos_of_pos hq) polynomial_upper_pos
      linarith

theorem candidateValue_strictMono : StrictMonoOn candidateValue (Set.Ioi (-7)) := by
  intro q hq r hr hqr
  have hq7 : 0 < 7+q := by change -7 < q at hq; linarith
  have hr7 : 0 < 7+r := by change -7 < r at hr; linarith
  unfold candidateValue
  apply (div_lt_div_iff₀ hq7 hr7).mpr
  nlinarith

theorem candidateValue_bounds {q : ℝ} (hq : 0 < q) (hz : polynomial q = 0) :
    (6929077063/10000000000 : ℝ) < candidateValue q ∧
      candidateValue q < 6929077064/10000000000 := by
  obtain ⟨hl, hu⟩ := root_rational_bounds hq hz
  have hd : 0 < 7+q := by linarith
  unfold candidateValue
  constructor
  · apply (lt_div_iff₀ hd).mpr
    linarith
  · apply (div_lt_iff₀ hd).mpr
    linarith

end KuramotoCore.S7Algebra

#print axioms KuramotoCore.S7Algebra.exists_unique_root
#print axioms KuramotoCore.S7Algebra.root_rational_bounds
#print axioms KuramotoCore.S7Algebra.candidateValue_bounds
