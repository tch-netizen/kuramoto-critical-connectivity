import KuramotoCore
import Mathlib.Tactic

/-! Algebraic mean-field synchronization; physical hypotheses will be supplied
by the cut-rotation theorem for complete graphs. -/
namespace KuramotoCore

theorem synchronous_of_positive_field {n : ℕ} (θ : Phase n) (C S : ℝ)
    (hpos : ∀ i, 0 < C * Real.cos (θ i) + S * Real.sin (θ i))
    (hperp : ∀ i, C * Real.sin (θ i) - S * Real.cos (θ i) = 0) :
    Synchronous θ := by
  let d : Fin n → ℝ := fun i => C * Real.cos (θ i) + S * Real.sin (θ i)
  have hc : ∀ i, d i * Real.cos (θ i) = C := by
    intro i
    have hu := Real.sin_sq_add_cos_sq (θ i)
    calc
      d i * Real.cos (θ i) =
          C * (Real.sin (θ i) ^ 2 + Real.cos (θ i) ^ 2) -
          Real.sin (θ i) * (C * Real.sin (θ i) - S * Real.cos (θ i)) := by
            dsimp [d]; ring
      _ = C := by rw [hu, hperp i]; ring
  have hs : ∀ i, d i * Real.sin (θ i) = S := by
    intro i
    have hu := Real.sin_sq_add_cos_sq (θ i)
    calc
      d i * Real.sin (θ i) =
          S * (Real.sin (θ i) ^ 2 + Real.cos (θ i) ^ 2) +
          Real.cos (θ i) * (C * Real.sin (θ i) - S * Real.cos (θ i)) := by
            dsimp [d]; ring
      _ = S := by rw [hu, hperp i]; ring
  have hd : ∀ i, (d i)^2 = C^2 + S^2 := by
    intro i
    calc
      (d i)^2 = (d i)^2 *
          (Real.sin (θ i)^2 + Real.cos (θ i)^2) := by
            rw [Real.sin_sq_add_cos_sq]; ring
      _ = (d i * Real.sin (θ i))^2 + (d i * Real.cos (θ i))^2 := by ring
      _ = C^2 + S^2 := by rw [hs i, hc i]; ring
  intro i j
  have hdi : 0 < d i := hpos i
  have hdj : 0 < d j := hpos j
  have heq : d i = d j := by nlinarith [hd i, hd j]
  have hcos : Real.cos (θ i) = Real.cos (θ j) := by
    apply (mul_left_cancel₀ (ne_of_gt hdi))
    rw [hc i, heq, hc j]
  have hsin : Real.sin (θ i) = Real.sin (θ j) := by
    apply (mul_left_cancel₀ (ne_of_gt hdi))
    rw [hs i, heq, hs j]
  have hdiff : Real.cos (θ i - θ j) = 1 := by
    rw [Real.cos_sub, hcos, hsin]
    nlinarith [Real.sin_sq_add_cos_sq (θ j)]
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (θ i - θ j)).mp hdiff
  exact ⟨k, by rw [← hk]; ring⟩

#print axioms synchronous_of_positive_field

end KuramotoCore
