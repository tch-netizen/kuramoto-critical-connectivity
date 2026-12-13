import ProjectiveNecessity
import OrderParameters

namespace KuramotoCore

theorem sum_cos_sub_all {n : ℕ} (θ : Phase n) :
    (∑ i : Fin n, ∑ j : Fin n, Real.cos (θ i - θ j)) = orderNormSq θ := by
  simp_rw [sum_cos_sub]
  unfold cosProjection
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  dsimp [orderNormSq, cosOrder, sinOrder]
  ring

theorem sum_cos_sq_lower {n : ℕ} (θ : Phase n) :
    (n : ℝ)^2 / 2 ≤ ∑ i : Fin n, ∑ j : Fin n, Real.cos (θ i - θ j)^2 := by
  have hterm (i j : Fin n) : Real.cos (θ i - θ j)^2 =
      (1 + Real.cos (2*θ i - 2*θ j))/2 := by
    have h := Real.cos_two_mul (θ i - θ j)
    rw [mul_sub] at h
    linarith
  have he : (∑ i : Fin n, ∑ j : Fin n, Real.cos (θ i - θ j)^2) =
      ((n : ℝ)^2 + orderNormSq (fun i => 2 * θ i))/2 := by
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib]
    rw [sum_cos_sub_all (fun i => 2 * θ i)]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  rw [he]
  have hn : 0 ≤ orderNormSq (fun i => 2 * θ i) :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

theorem projective_kernel_lower (x : ℝ) :
    -2 ≤ Real.cos x * (1 - Real.cos x) := by
  nlinarith [Real.neg_one_le_cos x, Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x)]

private theorem projective_ordered_double {n : ℕ} (G : Graph n)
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

/-- A physical local minimum with at most `q` missing nonself neighbors
per vertex has a quantitatively large first order parameter. -/
theorem localMinimum_orderNormSq_lower {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    {θ : Phase n} (h : IsLocalMinimum G θ) (q : ℝ)
    (hmissing : ∀ i : Fin n,
      (∑ j : Fin n, if j ≠ i ∧ ¬ G.Adj i j then (1 : ℝ) else 0) ≤ q) :
    (n : ℝ)^2 / 2 - 2 * (n : ℝ) * q ≤ orderNormSq θ := by
  classical
  let K : Fin n → Fin n → ℝ := fun i j =>
    Real.cos (θ i - θ j) * (1 - Real.cos (θ i - θ j))
  have hp : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then K i j else 0 := by
    dsimp [K]
    rw [projective_ordered_double]
    exact mul_nonneg (by norm_num) (localMinimum_projective_nonneg G h)
  have hrow (i : Fin n) : -2*q ≤
      ∑ j : Fin n, if j ≠ i ∧ ¬ G.Adj i j then K i j else 0 := by
    calc
      -2*q ≤ -2 * ∑ j : Fin n, if j ≠ i ∧ ¬ G.Adj i j then (1 : ℝ) else 0 :=
        mul_le_mul_of_nonpos_left (hmissing i) (by norm_num)
      _ = ∑ j : Fin n, if j ≠ i ∧ ¬ G.Adj i j then (-2 : ℝ) else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        split_ifs <;> ring
      _ ≤ ∑ j : Fin n, if j ≠ i ∧ ¬ G.Adj i j then K i j else 0 := by
        apply Finset.sum_le_sum
        intro j hj
        split_ifs
        · exact projective_kernel_lower _
        · exact le_rfl
  have hmiss : -2*(n : ℝ)*q ≤
      ∑ i : Fin n, ∑ j : Fin n, if j ≠ i ∧ ¬ G.Adj i j then K i j else 0 := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
    simpa only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm, mul_left_comm,
      mul_assoc] using hh
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, K i j) =
      (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then K i j else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if j ≠ i ∧ ¬ G.Adj i j then K i j else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases ha : G.Adj i j
    · simp [ha]
    · by_cases hji : j = i
      · subst j
        simp [K, ha]
      · simp [ha, hji]
  have he : (∑ i : Fin n, ∑ j : Fin n, K i j) = orderNormSq θ -
      ∑ i : Fin n, ∑ j : Fin n, Real.cos (θ i - θ j)^2 := by
    dsimp [K]
    simp_rw [mul_sub, mul_one, ← pow_two]
    simp only [Finset.sum_sub_distrib]
    rw [sum_cos_sub_all]
  have hs := sum_cos_sq_lower θ
  linarith

#print axioms sum_cos_sq_lower
#print axioms localMinimum_orderNormSq_lower

end KuramotoCore
