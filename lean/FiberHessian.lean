import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace KuramotoCore.FiberHessian

abbrev Vertex := Fin 16 × Fin 10

noncomputable def mean (v : Vertex → ℝ) (a : Fin 16) : ℝ :=
  (1 / 10 : ℝ) * ∑ b : Fin 10, v (a, b)

noncomputable def deviation (v : Vertex → ℝ) (p : Vertex) : ℝ := v p - mean v p.1

noncomputable def squareSum (v : Vertex → ℝ) : ℝ := ∑ p, (v p)^2

noncomputable def block (v : Vertex → ℝ) (k : Fin 16) : ℝ :=
  ∑ a : Fin 16, ∑ b : Fin 10, ∑ c : Fin 10, (v (a, b) - v (a + k, c))^2

noncomputable def matching (v : Vertex → ℝ) (k : Fin 16) : ℝ :=
  ∑ a : Fin 16, ∑ b : Fin 10, (v (a, b) - v (a + k, b))^2

noncomputable def clique (v : Vertex → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : Fin 16, ∑ b : Fin 10, ∑ c : Fin 10, (v (a, b) - v (a, c))^2

noncomputable def form (c1 c2 c3 : ℝ) (v : Vertex → ℝ) : ℝ :=
  clique v + c1 * block v 1 + c2 * block v 2 + c3 * block v 3 -
    c3 * (block v 5 - matching v 5)

noncomputable def meanForm (c1 c2 c3 : ℝ) (x : Fin 16 → ℝ) : ℝ :=
  ∑ a : Fin 16,
    (c1 * (x a - x (a + 1))^2 + c2 * (x a - x (a + 2))^2 +
    c3 * (x a - x (a + 3))^2 - (9 / 10 : ℝ) * c3 * (x a - x (a + 5))^2)

theorem mean_sum (v : Vertex → ℝ) (a : Fin 16) :
    ∑ b : Fin 10, v (a, b) = 10 * mean v a := by unfold mean; ring

theorem deviation_sum (v : Vertex → ℝ) (a : Fin 16) :
    ∑ b : Fin 10, deviation v (a, b) = 0 := by
  simp [deviation, Finset.sum_sub_distrib, mean_sum]

theorem restore (v : Vertex → ℝ) (a : Fin 16) (b : Fin 10) :
    v (a, b) = mean v a + deviation v (a, b) := by unfold deviation; ring

theorem sum_shift (f : Fin 16 → ℝ) (k : Fin 16) : ∑ a, f (a + k) = ∑ a, f a := by
  simpa using Equiv.sum_comp (Equiv.addRight k) f

theorem fiber_variance (v : Vertex → ℝ) (a : Fin 16) :
    ∑ b : Fin 10, (v (a, b))^2 =
      10 * (mean v a)^2 + ∑ b : Fin 10, (deviation v (a, b))^2 := by
  have ht (b : Fin 10) : (v (a, b))^2 = (mean v a)^2 +
      2 * mean v a * deviation v (a, b) + (deviation v (a, b))^2 := by
    rw [restore v a b]
    ring
  simp_rw [ht]
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, deviation_sum]

theorem total_variance (v : Vertex → ℝ) :
    squareSum v = 10 * (∑ a : Fin 16, (mean v a)^2) + squareSum (deviation v) := by
  calc
    squareSum v = ∑ a : Fin 16,
        (10 * (mean v a)^2 + ∑ b : Fin 10, (deviation v (a, b))^2) := by
      unfold squareSum
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a ha
      exact fiber_variance v a
    _ = _ := by simp [squareSum, Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.mul_sum]

theorem pair_block_decomposition (v : Vertex → ℝ) (a d : Fin 16) :
    (∑ b : Fin 10, ∑ c : Fin 10, (v (a, b) - v (d, c))^2) =
      100 * (mean v a - mean v d)^2 +
        10 * (∑ b : Fin 10, (deviation v (a, b))^2) +
        10 * (∑ c : Fin 10, (deviation v (d, c))^2) := by
  have ht (b c : Fin 10) : (v (a, b) - v (d, c))^2 =
      (mean v a - mean v d)^2 +
      2 * (mean v a - mean v d) * deviation v (a, b) -
      2 * (mean v a - mean v d) * deviation v (d, c) +
      (deviation v (a, b))^2 + (deviation v (d, c))^2 -
      2 * deviation v (a, b) * deviation v (d, c) := by
    rw [restore v a b, restore v d c]
    ring
  simp_rw [ht]
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, deviation_sum]
  ring

theorem pair_matching_decomposition (v : Vertex → ℝ) (a d : Fin 16) :
    (∑ b : Fin 10, (v (a, b) - v (d, b))^2) =
      10 * (mean v a - mean v d)^2 +
        ∑ b : Fin 10, (deviation v (a, b) - deviation v (d, b))^2 := by
  have ht (b : Fin 10) : (v (a, b) - v (d, b))^2 =
      (mean v a - mean v d)^2 +
      2 * (mean v a - mean v d) *
        (deviation v (a, b) - deviation v (d, b)) +
      (deviation v (a, b) - deviation v (d, b))^2 := by
    rw [restore v a b, restore v d b]
    ring
  simp_rw [ht]
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, deviation_sum]

theorem block_decomposition (v : Vertex → ℝ) (k : Fin 16) :
    block v k = 100 * (∑ a : Fin 16, (mean v a - mean v (a + k))^2) +
      20 * squareSum (deviation v) := by
  unfold block
  simp_rw [pair_block_decomposition]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_shift (fun a => ∑ b : Fin 10, (deviation v (a, b))^2) k]
  simp only [squareSum, Fintype.sum_prod_type]
  ring

theorem matching_decomposition (v : Vertex → ℝ) (k : Fin 16) :
    matching v k = 10 * (∑ a : Fin 16, (mean v a - mean v (a + k))^2) +
      matching (deviation v) k := by
  calc
    matching v k = ∑ a : Fin 16,
        (10 * (mean v a - mean v (a + k))^2 +
          ∑ b : Fin 10, (deviation v (a, b) - deviation v (a + k, b))^2) := by
      unfold matching
      apply Finset.sum_congr rfl
      intro a ha
      exact pair_matching_decomposition v a (a + k)
    _ = _ := by simp only [matching, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem clique_decomposition (v : Vertex → ℝ) : clique v = 10 * squareSum (deviation v) := by
  unfold clique
  simp_rw [pair_block_decomposition]
  simp [squareSum, Fintype.sum_prod_type, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem form_decomposition (c1 c2 c3 : ℝ) (v : Vertex → ℝ) :
    form c1 c2 c3 v = 100 * meanForm c1 c2 c3 (mean v) +
      10 * (1 + 2 * c1 + 2 * c2) * squareSum (deviation v) +
      c3 * matching (deviation v) 5 := by
  unfold form
  rw [clique_decomposition, block_decomposition, block_decomposition,
    block_decomposition, block_decomposition, matching_decomposition]
  unfold meanForm
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem block_neg (v : Vertex → ℝ) (k : Fin 16) : block v (-k) = block v k := by
  calc
    block v (-k) = ∑ a : Fin 16, ∑ b : Fin 10, ∑ c : Fin 10,
        (v (a + k, b) - v (a, c))^2 := by
      symm
      simpa [block, add_assoc] using
        sum_shift (fun a => ∑ b : Fin 10, ∑ c : Fin 10, (v (a, b) - v (a + -k, c))^2) k
    _ = block v k := by
      unfold block
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro c hc
      ring

theorem matching_neg (v : Vertex → ℝ) (k : Fin 16) : matching v (-k) = matching v k := by
  calc
    matching v (-k) = ∑ a : Fin 16, ∑ b : Fin 10, (v (a + k, b) - v (a, b))^2 := by
      symm
      simpa [matching, add_assoc] using
        sum_shift (fun a => ∑ b : Fin 10, (v (a, b) - v (a + -k, b))^2) k
    _ = matching v k := by
      unfold matching
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      ring

theorem squareSum_nonneg (v : Vertex → ℝ) : 0 ≤ squareSum v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem matching_nonneg (v : Vertex → ℝ) (k : Fin 16) : 0 ≤ matching v k := by
  apply Finset.sum_nonneg
  intro a ha
  apply Finset.sum_nonneg
  intro b hb
  exact sq_nonneg _

theorem grounded_squareSum_le (v : Vertex → ℝ) (hanchor : v (0, 0) = 0) :
    squareSum v ≤ 20 * (∑ a : Fin 16, (mean v a - mean v 0)^2) +
      321 * squareSum (deviation v) := by
  have hx0 : mean v 0 = -deviation v (0, 0) := by
    have h := restore v 0 0
    rw [hanchor] at h
    linarith
  have h00 : (mean v 0)^2 ≤ squareSum (deviation v) := by
    rw [hx0, neg_sq]
    exact Finset.single_le_sum (fun p hp => sq_nonneg _) (Finset.mem_univ (0, 0))
  have hmean : (∑ a : Fin 16, (mean v a)^2) ≤
      2 * (∑ a : Fin 16, (mean v a - mean v 0)^2) + 32 * (mean v 0)^2 := by
    have ht : (∑ a : Fin 16, (mean v a)^2) ≤
        ∑ a : Fin 16, (2 * (mean v a - mean v 0)^2 + 2 * (mean v 0)^2) := by
      apply Finset.sum_le_sum
      intro a ha
      nlinarith [sq_nonneg (mean v a - 2 * mean v 0)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at ht
    nlinarith
  rw [total_variance]
  nlinarith

theorem grounded_coercivity (c1 c2 c3 : ℝ) (v : Vertex → ℝ)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (hanchor : v (0, 0) = 0)
    (hmean : (1 / 1000 : ℝ) * (∑ a : Fin 16, (mean v a - mean v 0)^2) ≤
      meanForm c1 c2 c3 (mean v)) :
    (1 / 10000 : ℝ) * squareSum v ≤ form c1 c2 c3 v := by
  rw [form_decomposition]
  have hW := squareSum_nonneg (deviation v)
  have hD : 0 ≤ ∑ a : Fin 16, (mean v a - mean v 0)^2 :=
    Finset.sum_nonneg (fun a ha => sq_nonneg _)
  have hA := mul_nonneg hc1 hW
  have hB := mul_nonneg hc2 hW
  have hR := mul_nonneg hc3 (matching_nonneg (deviation v) 5)
  have hg := grounded_squareSum_le v hanchor
  nlinarith

end KuramotoCore.FiberHessian
