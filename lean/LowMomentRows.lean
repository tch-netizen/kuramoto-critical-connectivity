import MissingDisk
import Mathlib.Algebra.Order.Chebyshev

namespace KuramotoCore

private theorem finite_unit_pair_bound {n : ℕ} (S : Finset (Fin n))
    (x y : Fin n → ℝ) (hu : ∀ i ∈ S, x i ^2 + y i ^2 = 1) :
    (∑ i ∈ S, x i)^2 + (∑ i ∈ S, y i)^2 ≤ (S.card : ℝ)^2 := by
  have he : (∑ i ∈ S, ∑ j ∈ S, (x i*x j + y i*y j)) =
      (∑ i ∈ S, x i)^2 + (∑ i ∈ S, y i)^2 := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    ring
  rw [← he]
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      nlinarith [hu i hi, hu j hj, sq_nonneg (x i-x j), sq_nonneg (y i-y j)]
    _ = _ := by simp; ring

noncomputable def missingAbsCos {n : ℕ} (G : Graph n) (θ : Phase n) (i : Fin n) : ℝ := by
  classical
  exact ∑ j : Fin n, if j ≠ i ∧ ¬ G.Adj i j then |Real.cos (θ i - θ j)| else 0

noncomputable def missingProjective {n : ℕ} (G : Graph n) (θ : Phase n) : ℝ := by
  classical
  exact ∑ i : Fin n, ∑ j : Fin n, if j ≠ i ∧ ¬ G.Adj i j then
    Real.cos (θ i - θ j) * (1 - Real.cos (θ i - θ j)) else 0

theorem missingAbsCos_nonneg {n : ℕ} (G : Graph n) (θ : Phase n) (i : Fin n) :
    0 ≤ missingAbsCos G θ i := by
  classical
  unfold missingAbsCos
  apply Finset.sum_nonneg
  intro j hj
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

theorem localMinimum_row_abs_cos_bound {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (i : Fin n) :
    missingAbsCos G θ i ^2 + sinProjection θ i ^2 ≤ missingCount G i ^2 := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun j => j ≠ i ∧ ¬ G.Adj i j)
  have hh := finite_unit_pair_bound S (fun j => |Real.cos (θ i - θ j)|)
    (fun j => Real.sin (θ i - θ j)) (by
      intro j hj
      rw [sq_abs]
      nlinarith [Real.sin_sq_add_cos_sq (θ i - θ j)])
  rw [localMinimum_missing_sin G h i]
  simpa [S, Finset.sum_filter, missingAbsCos, missingSin, missingCount, Finset.sum_boole] using hh

theorem projective_kernel_abs_lower (x : ℝ) :
    -2 * |Real.cos x| ≤ Real.cos x * (1 - Real.cos x) := by
  by_cases hc : 0 ≤ Real.cos x
  · rw [abs_of_nonneg hc]
    nlinarith [Real.cos_le_one x]
  · have hn : Real.cos x < 0 := lt_of_not_ge hc
    rw [abs_of_neg hn]
    nlinarith [Real.neg_one_le_cos x]

theorem missingProjective_lower {n : ℕ} (G : Graph n) (θ : Phase n) :
    -2 * (∑ i : Fin n, missingAbsCos G θ i) ≤ missingProjective G θ := by
  classical
  unfold missingAbsCos missingProjective
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  split_ifs
  · exact projective_kernel_abs_lower _
  · norm_num

theorem localMinimum_global_row_bound {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (q : ℝ) (hq : 0 ≤ q)
    (hmiss : ∀ i, missingCount G i ≤ q) :
    (∑ i : Fin n, missingAbsCos G θ i)^2 +
      (n : ℝ) * (∑ i : Fin n, sinProjection θ i ^2) ≤ (n : ℝ)^2 * q^2 := by
  have hr (i : Fin n) : missingAbsCos G θ i ^2 + sinProjection θ i ^2 ≤ q^2 := by
    have hh := localMinimum_row_abs_cos_bound G h i
    have hm := hmiss i
    have hm0 := missingCount_nonneg G i
    nlinarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hr i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
  have hm := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ n from Nat.cast_nonneg n)
  have hc : (∑ i : Fin n, missingAbsCos G θ i)^2 ≤
      (n : ℝ) * ∑ i : Fin n, missingAbsCos G θ i ^2 := by
    simpa using (sq_sum_le_card_mul_sum_sq
      (s := Finset.univ) (f := fun i : Fin n => missingAbsCos G θ i))
  nlinarith

theorem sum_cos_sq_exact {n : ℕ} (θ : Phase n) :
    (∑ i : Fin n, ∑ j : Fin n, Real.cos (θ i - θ j)^2) =
      ((n : ℝ)^2 + orderNormSq (fun i => 2*θ i))/2 := by
  have hterm (i j : Fin n) : Real.cos (θ i - θ j)^2 =
      (1 + Real.cos (2*θ i - 2*θ j))/2 := by
    have hh := Real.cos_two_mul (θ i-θ j)
    rw [mul_sub] at hh
    linarith
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [sum_cos_sub_all (fun i => 2 * θ i)]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

private theorem ordered_projective_eq_two {n : ℕ} (G : Graph n)
    [DecidableRel G.Adj] (θ : Phase n) :
    (∑ i : Fin n, ∑ j : Fin n,
      if G.Adj i j then Real.cos (θ i - θ j) * (1 - Real.cos (θ i - θ j)) else 0) =
      2 * projectiveForm G θ := by
  classical
  let f := fun i j : Fin n => if i < j ∧ G.Adj i j then
    Real.cos (θ i - θ j) * (1 - Real.cos (θ i - θ j)) else (0 : ℝ)
  have ht (i j : Fin n) :
      (if G.Adj i j then Real.cos (θ i - θ j) * (1 - Real.cos (θ i - θ j)) else 0) =
        f i j + f j i := by
    by_cases ha : G.Adj i j
    · have hn : i ≠ j := G.ne_of_adj ha
      rcases lt_or_gt_of_ne hn with hij | hji
      · simp [f, ha, hij, not_lt_of_ge (le_of_lt hij)]
      · have hc : Real.cos (θ i - θ j) = Real.cos (θ j - θ i) := by
          rw [← Real.cos_neg (θ i - θ j), neg_sub]
        simp [f, ha, G.adj_symm ha, hji, not_lt_of_ge (le_of_lt hji), hc]
    · have hb : ¬ G.Adj j i := by simpa only [G.adj_comm] using ha
      simp [f, ha, hb]
  simp_rw [ht, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j : Fin n => f j i)]
  have he : projectiveForm G θ = ∑ i : Fin n, ∑ j : Fin n, f i j := by
    unfold projectiveForm
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases ha : i < j ∧ G.Adj i j <;> simp [f, ha]
  rw [he]
  ring

theorem localMinimum_missingProjective_upper {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) :
    missingProjective G θ ≤ orderNormSq θ -
      ((n : ℝ)^2 + orderNormSq (fun i => 2*θ i))/2 := by
  classical
  let K : Fin n → Fin n → ℝ := fun i j =>
    Real.cos (θ i - θ j) * (1 - Real.cos (θ i - θ j))
  have hp : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then K i j else 0 := by
    dsimp [K]
    rw [ordered_projective_eq_two]
    exact mul_nonneg (by norm_num) (localMinimum_projective_nonneg G h)
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, K i j) =
      (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then K i j else 0) + missingProjective G θ := by
    unfold missingProjective
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases ha : G.Adj i j
    · simp [K, ha]
    · by_cases hji : j = i
      · subst j; simp [K, ha]
      · simp [K, ha, hji]
  have he : (∑ i : Fin n, ∑ j : Fin n, K i j) = orderNormSq θ -
      ((n : ℝ)^2 + orderNormSq (fun i => 2*θ i))/2 := by
    dsimp [K]
    simp_rw [mul_sub, mul_one, ← pow_two]
    simp only [Finset.sum_sub_distrib]
    rw [sum_cos_sub_all, sum_cos_sq_exact]
  linarith

#print axioms localMinimum_row_abs_cos_bound
#print axioms missingProjective_lower
#print axioms localMinimum_global_row_bound
#print axioms localMinimum_missingProjective_upper

end KuramotoCore
