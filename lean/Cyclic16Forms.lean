import KuramotoCore
import Mathlib.Tactic

namespace KuramotoCore

noncomputable def rationalCyclicForm (x : Fin 16 → ℝ) : ℝ :=
  ∑ a : Fin 16,
    ((4619/5000 : ℝ) * (x a - x (a+1))^2 +
    (7071/10000 : ℝ) * (x a - x (a+2))^2 +
    (1913/5000 : ℝ) * (x a - x (a+3))^2 -
    (34443/100000 : ℝ) * (x a - x (a+5))^2)

noncomputable def cyclicQuotientForm (c1 c2 c3 : ℝ) (x : Fin 16 → ℝ) : ℝ :=
  ∑ a : Fin 16,
    (c1 * (x a - x (a+1))^2 + c2 * (x a - x (a+2))^2 +
    c3 * (x a - x (a+3))^2 - (9/10 : ℝ)*c3 * (x a - x (a+5))^2)

theorem rationalCyclicForm_le (c1 c2 c3 : ℝ) (x : Fin 16 → ℝ)
    (hc1 : (4619/5000 : ℝ) ≤ c1) (hc2 : (7071/10000 : ℝ) ≤ c2)
    (hc3lo : (1913/5000 : ℝ) ≤ c3) (hc3hi : c3 ≤ (3827/10000 : ℝ)) :
    rationalCyclicForm x ≤ cyclicQuotientForm c1 c2 c3 x := by
  unfold rationalCyclicForm cyclicQuotientForm
  apply Finset.sum_le_sum
  intro a ha
  have h1 := mul_le_mul_of_nonneg_right hc1 (sq_nonneg (x a - x (a+1)))
  have h2 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg (x a - x (a+2)))
  have h3 := mul_le_mul_of_nonneg_right hc3lo (sq_nonneg (x a - x (a+3)))
  have h5 := mul_le_mul_of_nonneg_right hc3hi (sq_nonneg (x a - x (a+5)))
  nlinarith

end KuramotoCore
