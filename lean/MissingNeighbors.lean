import OrderParameters
import CutRotation

namespace KuramotoCore

noncomputable def missingCount {n : ℕ} (G : Graph n) (i : Fin n) : ℝ := by
  classical
  exact ∑ j : Fin n, if j ≠ i ∧ ¬ G.Adj i j then (1 : ℝ) else 0

theorem missingCount_eq_sum {n : ℕ} (G : Graph n) [DecidableRel G.Adj] (i : Fin n) :
    missingCount G i = ∑ j : Fin n, if j ≠ i ∧ ¬ G.Adj i j then (1 : ℝ) else 0 := by
  unfold missingCount
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs <;> rfl

theorem missingCount_nonneg {n : ℕ} (G : Graph n) (i : Fin n) :
    0 ≤ missingCount G i := by
  classical
  unfold missingCount
  apply Finset.sum_nonneg
  intro j hj
  split_ifs <;> norm_num

theorem degree_add_missingCount {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    (i : Fin n) : (G.degree i : ℝ) + missingCount G i = (n : ℝ) - 1 := by
  classical
  have hd : (∑ j : Fin n, if G.Adj i j then (1 : ℝ) else 0) = (G.degree i : ℝ) := by
    simp only [Finset.sum_boole, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  have ht (j : Fin n) :
      (if G.Adj i j then (1 : ℝ) else 0) +
      (if j ≠ i ∧ ¬ G.Adj i j then (1 : ℝ) else 0) =
      1 - (if j = i then (1 : ℝ) else 0) := by
    by_cases he : j = i
    · subst j; simp
    · by_cases ha : G.Adj i j <;> simp [he, ha]
  have hs := congrArg (fun f : Fin n → ℝ => ∑ j, f j) (funext ht)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
  rw [hd] at hs
  rw [missingCount_eq_sum]
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, if_true] using hs

theorem localMinimum_projection_bounds {n : ℕ} (G : Graph n)
    [DecidableRel G.Adj] {θ : Phase n} (h : IsLocalMinimum G θ) (i : Fin n) :
    1 - missingCount G i ≤ cosProjection θ i ∧
      -missingCount G i ≤ sinProjection θ i ∧ sinProjection θ i ≤ missingCount G i := by
  classical
  let a : ℝ := ∑ j : Fin n, if G.Adj i j then Real.cos (θ i - θ j) else 0
  let b : ℝ := ∑ j : Fin n, if j ≠ i ∧ ¬ G.Adj i j then Real.cos (θ i - θ j) else 0
  let c : ℝ := ∑ j : Fin n, if j ≠ i ∧ ¬ G.Adj i j then Real.sin (θ i - θ j) else 0
  have hc : cosProjection θ i = a + b + 1 := by
    rw [← sum_cos_sub]
    have ht (j : Fin n) : Real.cos (θ i - θ j) =
        (if G.Adj i j then Real.cos (θ i - θ j) else 0) +
        (if j ≠ i ∧ ¬ G.Adj i j then Real.cos (θ i - θ j) else 0) +
        (if j = i then 1 else 0) := by
      by_cases he : j = i
      · subst j; simp
      · by_cases ha : G.Adj i j <;> simp [he, ha]
    calc
      _ = ∑ j : Fin n, ((if G.Adj i j then Real.cos (θ i - θ j) else 0) +
          (if j ≠ i ∧ ¬ G.Adj i j then Real.cos (θ i - θ j) else 0) +
          (if j = i then 1 else 0)) := Finset.sum_congr rfl (fun j _ => ht j)
      _ = _ := by simp [Finset.sum_add_distrib, a, b]
  have hs : sinProjection θ i = c := by
    rw [← sum_sin_sub]
    have ht (j : Fin n) : Real.sin (θ i - θ j) =
        (if G.Adj i j then Real.sin (θ i - θ j) else 0) +
        (if j ≠ i ∧ ¬ G.Adj i j then Real.sin (θ i - θ j) else 0) := by
      by_cases he : j = i
      · subst j; simp
      · by_cases ha : G.Adj i j <;> simp [he, ha]
    calc
      _ = ∑ j : Fin n, ((if G.Adj i j then Real.sin (θ i - θ j) else 0) +
          (if j ≠ i ∧ ¬ G.Adj i j then Real.sin (θ i - θ j) else 0)) :=
        Finset.sum_congr rfl (fun j _ => ht j)
      _ = _ := by rw [Finset.sum_add_distrib, (localMinimum_vertex_conditions G h i).1, zero_add]
  have hb : -missingCount G i ≤ b := by
    rw [neg_le_iff_add_nonneg]
    change 0 ≤ (∑ j : Fin n, if j ≠ i ∧ ¬ G.Adj i j then Real.cos (θ i - θ j) else 0) + _
    unfold missingCount
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro j hj
    split_ifs <;> nlinarith [Real.neg_one_le_cos (θ i - θ j)]
  have hcl : -missingCount G i ≤ c := by
    rw [neg_le_iff_add_nonneg]
    change 0 ≤ (∑ j : Fin n, if j ≠ i ∧ ¬ G.Adj i j then Real.sin (θ i - θ j) else 0) + _
    unfold missingCount
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro j hj
    split_ifs <;> nlinarith [Real.neg_one_le_sin (θ i - θ j)]
  have hcu : c ≤ missingCount G i := by
    unfold c missingCount
    apply Finset.sum_le_sum
    intro j hj
    split_ifs <;> nlinarith [Real.sin_le_one (θ i - θ j)]
  have ha : 0 ≤ a := (localMinimum_vertex_conditions G h i).2
  rw [hc, hs]
  exact ⟨by linarith, hcl, hcu⟩

theorem positive_projection_of_order_bound {n : ℕ} (G : Graph n)
    [DecidableRel G.Adj] {θ : Phase n} (h : IsLocalMinimum G θ)
    (q : ℝ) (_hq : 0 ≤ q) (hmiss : ∀ i, missingCount G i ≤ q)
    (hr : 2 * q^2 < orderNormSq θ) : ∀ i, 0 < cosProjection θ i := by
  intro i
  obtain ⟨hc, hslo, hshi⟩ := localMinimum_projection_bounds G h i
  have hm := hmiss i
  by_contra hn
  have hc0 : cosProjection θ i ≤ 0 := le_of_not_gt hn
  have hcprod : 0 ≤ (q + cosProjection θ i) * (q - cosProjection θ i) :=
    mul_nonneg (by linarith) (by linarith)
  have hsprod : 0 ≤ (q + sinProjection θ i) * (q - sinProjection θ i) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [projection_sq θ i]

#print axioms missingCount_nonneg
#print axioms degree_add_missingCount
#print axioms localMinimum_projection_bounds
#print axioms positive_projection_of_order_bound

end KuramotoCore
