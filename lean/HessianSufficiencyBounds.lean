import HessianNecessity
import Mathlib.Data.Complex.Trigonometric

open scoped BigOperators Topology
open Set Filter

namespace KuramotoCore.HessianSufficiency

/-- A uniform second-order remainder estimate for one physical edge. -/
theorem edge_taylor_bound (a d ε : ℝ) (hd : |d| ≤ 1) (hsmall : |d| ≤ ε) :
    |(1 - Real.cos (a + d)) - (1 - Real.cos a) - Real.sin a * d -
      (1 / 2 : ℝ) * Real.cos a * d ^ 2| ≤ 2 * ε * d ^ 2 := by
  have h3 : |d| ^ 3 ≤ ε * d ^ 2 := by
    calc
      |d| ^ 3 = |d| * d ^ 2 := by rw [← sq_abs d]; ring
      _ ≤ ε * d ^ 2 := mul_le_mul_of_nonneg_right hsmall (sq_nonneg d)
  have h4 : |d| ^ 4 ≤ |d| ^ 3 := by
    calc
      |d| ^ 4 = |d| * |d| ^ 3 := by ring
      _ ≤ 1 * |d| ^ 3 := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = |d| ^ 3 := one_mul _
  have hε : 0 ≤ ε := (abs_nonneg d).trans hsmall
  have hc : |Real.cos d - (1 - d ^ 2 / 2)| ≤ ε * d ^ 2 := by
    have h := Real.cos_bound hd
    nlinarith [abs_nonneg (Real.cos d - (1 - d ^ 2 / 2)), pow_nonneg (abs_nonneg d) 4]
  have hs : |Real.sin d - d| ≤ ε * d ^ 2 := by
    have h := Real.sin_bound hd
    have ht := abs_sub_le (Real.sin d) (d - d ^ 3 / 6) d
    have he : |(d - d ^ 3 / 6) - d| = |d| ^ 3 / 6 := by
      rw [show (d - d ^ 3 / 6) - d = -(d ^ 3 / 6) by ring]
      simp [abs_div, abs_pow]
    rw [he] at ht
    nlinarith [pow_nonneg (abs_nonneg d) 4]
  have hca : |Real.cos a| * |Real.cos d - (1 - d ^ 2 / 2)| ≤ ε * d ^ 2 := by
    calc
      _ ≤ 1 * |Real.cos d - (1 - d ^ 2 / 2)| :=
        mul_le_mul_of_nonneg_right (Real.abs_cos_le_one a) (abs_nonneg _)
      _ ≤ ε * d ^ 2 := by simpa using hc
  have hsa : |Real.sin a| * |Real.sin d - d| ≤ ε * d ^ 2 := by
    calc
      _ ≤ 1 * |Real.sin d - d| :=
        mul_le_mul_of_nonneg_right (Real.abs_sin_le_one a) (abs_nonneg _)
      _ ≤ ε * d ^ 2 := by simpa using hs
  calc
    _ = |-(Real.cos a * (Real.cos d - (1 - d ^ 2 / 2))) +
        Real.sin a * (Real.sin d - d)| := by
      congr 1
      rw [Real.cos_add]
      ring
    _ ≤ |Real.cos a| * |Real.cos d - (1 - d ^ 2 / 2)| +
        |Real.sin a| * |Real.sin d - d| := by
      have ht := abs_add (-(Real.cos a * (Real.cos d - (1 - d ^ 2 / 2))))
        (Real.sin a * (Real.sin d - d))
      simp only [abs_neg] at ht
      simpa only [abs_mul] using ht
    _ ≤ 2 * ε * d ^ 2 := by linarith

noncomputable def linearForm {n : ℕ} (G : Graph n) (θ v : Phase n) : ℝ := by
  classical
  exact ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ G.Adj i j then
    Real.sin (θ i - θ j) * (v i - v j) else 0

noncomputable def edgeSquares {n : ℕ} (G : Graph n) (v : Phase n) : ℝ := by
  classical
  exact ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ G.Adj i j then (v i - v j)^2 else 0

theorem energy_taylor_lower {n : ℕ} (G : Graph n) (θ v : Phase n) (ε : ℝ)
    (hsmall : ∀ i j, |v i - v j| ≤ ε)
    (hunit : ∀ i j, |v i - v j| ≤ 1) :
    energy G θ + linearForm G θ v + (1 / 2 : ℝ) * hessianForm G θ v -
      2 * ε * edgeSquares G v ≤ energy G (fun i => θ i + v i) := by
  classical
  unfold energy linearForm hessianForm edgeSquares
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro j hj
  split_ifs with hedge
  · have h := neg_le_of_abs_le (edge_taylor_bound (θ i - θ j) (v i - v j) ε
      (hunit i j) (hsmall i j))
    rw [show (θ i + v i) - (θ j + v j) = (θ i - θ j) + (v i - v j) by ring]
    linarith
  · simp

theorem edgeSquares_le {n : ℕ} (G : Graph n) (v : Phase n) :
    edgeSquares G v ≤ 4 * (n : ℝ)^2 * ∑ i, (v i)^2 := by
  classical
  let S : ℝ := ∑ i, (v i)^2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i hi => sq_nonneg _)
  have hi (i : Fin n) : (v i)^2 ≤ S :=
    Finset.single_le_sum (fun j hj => sq_nonneg _) (Finset.mem_univ i)
  have hd (i j : Fin n) : (v i - v j)^2 ≤ 4 * S := by
    nlinarith [hi i, hi j, sq_nonneg (v i + v j)]
  have hs : edgeSquares G v ≤ ∑ _i : Fin n, ∑ _j : Fin n, 4 * S := by
    unfold edgeSquares
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    split_ifs
    · exact hd i j
    · positivity
  simpa [S, pow_two, mul_assoc, mul_left_comm, mul_comm] using hs

end KuramotoCore.HessianSufficiency
