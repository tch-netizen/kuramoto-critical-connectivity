import KuramotoCore
import Mathlib.Tactic

namespace KuramotoCore

noncomputable def cosOrder {n : ℕ} (θ : Phase n) : ℝ := ∑ i, Real.cos (θ i)
noncomputable def sinOrder {n : ℕ} (θ : Phase n) : ℝ := ∑ i, Real.sin (θ i)
noncomputable def orderNormSq {n : ℕ} (θ : Phase n) : ℝ := cosOrder θ ^ 2 + sinOrder θ ^ 2
noncomputable def cosProjection {n : ℕ} (θ : Phase n) (i : Fin n) : ℝ :=
  cosOrder θ * Real.cos (θ i) + sinOrder θ * Real.sin (θ i)
noncomputable def sinProjection {n : ℕ} (θ : Phase n) (i : Fin n) : ℝ :=
  cosOrder θ * Real.sin (θ i) - sinOrder θ * Real.cos (θ i)

theorem sum_cos_sub {n : ℕ} (θ : Phase n) (i : Fin n) :
    (∑ j : Fin n, Real.cos (θ i - θ j)) = cosProjection θ i := by
  simp_rw [Real.cos_sub]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  dsimp [cosProjection, cosOrder, sinOrder]; ring

theorem sum_sin_sub {n : ℕ} (θ : Phase n) (i : Fin n) :
    (∑ j : Fin n, Real.sin (θ i - θ j)) = sinProjection θ i := by
  simp_rw [Real.sin_sub]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  dsimp [sinProjection, cosOrder, sinOrder]; ring

theorem projection_sq {n : ℕ} (θ : Phase n) (i : Fin n) :
    cosProjection θ i ^ 2 + sinProjection θ i ^ 2 = orderNormSq θ := by
  calc
    _ = orderNormSq θ * (Real.sin (θ i)^2 + Real.cos (θ i)^2) := by
      dsimp [cosProjection, sinProjection, orderNormSq]; ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

#print axioms sum_cos_sub
#print axioms sum_sin_sub
#print axioms projection_sq

end KuramotoCore
