import QuarterTilt

/-!
# Neutral directions and the fourth harmonic

The two coordinate tests give a nontrivial mean-zero direction whenever
at least two phases on the square are distinct. No lower bound on degree
and no stationarity equation are needed here.
-/

noncomputable section
open Finset Real
namespace Dynamics.Quarter
variable {n : ℕ}

/-- Exact fourth-harmonic alignment forces every pair to be separated
by a multiple of a quarter turn. -/
theorem square_of_fourth (θ : Phase n) (h : ∀ i j, cos (4*(θ i-θ j)) = 1) :
    Square θ := by
  intro i j
  let x := θ i - θ j
  have hc : cos (4*x) = 1 := h i j
  rw [show 4*x = 2*(2*x) by ring, cos_two_mul, cos_two_mul] at hc
  have hp : (cos x - 1) * (cos x * (cos x * (cos x + 1))) = 0 := by
    linear_combination hc / 8
  rcases mul_eq_zero.mp hp with ha|ha
  · exact Or.inl (sub_eq_zero.mp ha)
  rcases mul_eq_zero.mp ha with hb|hb
  · exact Or.inr (Or.inl hb)
  rcases mul_eq_zero.mp hb with hc|hc
  · exact Or.inr (Or.inl hc)
  exact Or.inr (Or.inr (show cos x = -1 by linarith only [hc]))

/-- At least one of the two centered coordinates is a nonzero neutral
direction, covering disconnected corner subgraphs as well. -/
theorem neutral {G : Graph n} {θ : Phase n} (sq : Square θ)
    (pos : ∀ v, 0 ≤ second G θ v) (hns : ∃ i j, cos (θ i - θ j) ≠ 1) :
    ∃ v : Phase n, (∑ i,v i) = 0 ∧ v ≠ 0 ∧ second G θ v = 0 := by
  obtain ⟨i,j,hij⟩ := hns
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hk := tilt_kernel (e := 0) sq pos (by simp [second, d]) 1
  have ex : tx θ 0 1 = X θ := by funext k; simp [tx, X]
  have ey : ty θ 0 1 = Y θ := by funext k; simp [ty, Y]
  have hx : second G θ (X θ) = 0 := by rw [← ex]; exact hk.1
  have hy : second G θ (Y θ) = 0 := by rw [← ey]; exact hk.2
  have hne : centre (X θ) ≠ 0 ∨ centre (Y θ) ≠ 0 := by
    by_cases hX : centre (X θ) = 0
    · right
      intro hY
      have h := chord θ (i,j)
      rw [← d_centre (X θ), ← d_centre (Y θ), hX, hY] at h
      simp only [d, Pi.zero_apply, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at h
      exact hij (by linarith only [h])
    · exact Or.inl hX
  rcases hne with h|h
  · exact ⟨centre (X θ), centre_sum _ hn, h, by simpa only [second, d_centre] using hx⟩
  · exact ⟨centre (Y θ), centre_sum _ hn, h, by simpa only [second, d_centre] using hy⟩

end Dynamics.Quarter

#print axioms Dynamics.Quarter.neutral
#print axioms Dynamics.Quarter.square_of_fourth
