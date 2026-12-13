import Circulant16Stationarity
import FiberHessian

open scoped BigOperators

namespace KuramotoCore.Circulant16

private noncomputable def stepForm (v : Vertex → ℝ) (k : Fin 16) : ℝ :=
  ∑ a : Fin 16, ∑ b : Fin 10, ∑ c : Fin 10,
    if connection (k, c - b) then cos16 k * (v (a, b) - v (a + k, c))^2 else 0

private theorem stepForm_zero (v : Vertex → ℝ) : stepForm v 0 = FiberHessian.block v 0 := by
  unfold stepForm FiberHessian.block
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro c hc
  by_cases hbc : b = c
  · subst c
    simp [connection, fullSteps, boundarySteps]
  · have hcb : c - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hbc)
    simp [connection, fullSteps, boundarySteps, cos16, hcb]

private theorem stepForm_full (v : Vertex → ℝ) (k : Fin 16) (hk : k ∈ fullSteps) :
    stepForm v k = cos16 k * FiberHessian.block v k := by
  simp [stepForm, connection, hk, FiberHessian.block, Finset.mul_sum]

private theorem stepForm_boundary (v : Vertex → ℝ) (k : Fin 16)
    (h0 : k ≠ 0) (hf : k ∉ fullSteps) (hb : k ∈ boundarySteps) :
    stepForm v k = cos16 k * (FiberHessian.block v k - FiberHessian.matching v k) := by
  have ht (a : Fin 16) (b c : Fin 10) :
      (if connection (k, c-b) then cos16 k * (v (a,b)-v (a+k,c))^2 else 0) =
      cos16 k * ((v (a,b)-v (a+k,c))^2 -
        if c = b then (v (a,b)-v (a+k,c))^2 else 0) := by
    by_cases hcb : c = b
    · subst c
      simp [connection, h0, hf, hb]
    · have hz : c-b ≠ 0 := sub_ne_zero.mpr hcb
      simp [connection, h0, hf, hb, hcb, hz]
  unfold stepForm
  simp_rw [ht, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp [FiberHessian.block, FiberHessian.matching, Finset.sum_sub_distrib]

private theorem stepForm_other (v : Vertex → ℝ) (k : Fin 16)
    (h0 : k ≠ 0) (hf : k ∉ fullSteps) (hb : k ∉ boundarySteps) : stepForm v k = 0 := by
  simp [stepForm, connection, h0, hf, hb]

private theorem stepForm_cases (v : Vertex → ℝ) (k : Fin 16) :
    stepForm v k = if k = 0 then FiberHessian.block v 0
      else if k ∈ fullSteps then cos16 k * FiberHessian.block v k
      else if k ∈ boundarySteps then cos16 k *
        (FiberHessian.block v k - FiberHessian.matching v k) else 0 := by
  by_cases h0 : k = 0
  · subst k
    simp only [ite_true]
    exact stepForm_zero v
  · by_cases hf : k ∈ fullSteps
    · simp only [h0, hf, ite_false, ite_true]
      exact stepForm_full v k hf
    · by_cases hb : k ∈ boundarySteps
      · simp only [h0, hf, hb, ite_false, ite_true]
        exact stepForm_boundary v k h0 hf hb
      · simp only [h0, hf, hb, ite_false]
        exact stepForm_other v k h0 hf hb

private theorem hessian_step_sum (v : Phase 160) :
    hessianForm graph phase v = (1/2 : ℝ) * ∑ k : Fin 16,
      stepForm (fun p => v (labels p)) k := by
  rw [hessian_product]
  congr 1
  simp only [Fintype.sum_prod_type]
  have hinner (a : Fin 16) (b : Fin 10) :
      (∑ d : Fin 16, ∑ c : Fin 10,
        if productGraph.Adj (a,b) (d,c) then
          Real.cos (phaseP (a,b)-phaseP (d,c)) *
            (v (labels (a,b))-v (labels (d,c)))^2 else 0) =
      ∑ k : Fin 16, ∑ c : Fin 10,
        if connection (k,c-b) then cos16 k *
          (v (labels (a,b))-v (labels (a+k,c)))^2 else 0 := by
    rw [← Equiv.sum_comp (Equiv.addLeft a)]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro c hc
    have hcos : Real.cos (phaseP (a,b)-phaseP (a+k,c)) = cos16 k := by
      change Real.cos (angle16 a-angle16 (a+k)) = cos16 k
      rw [cos_angle16_sub]
      have he : a-(a+k) = -k := by abel
      rw [he, cos16_neg]
    simp only [Equiv.coe_addLeft, productGraph, Prod.mk_sub_mk, add_sub_cancel_left, hcos]
  simp_rw [hinner]
  unfold stepForm
  simp_rw [Finset.sum_comm (f := fun (b : Fin 10) (k : Fin 16) =>
    ∑ c : Fin 10, if connection (k,c-b) then _ else _)]
  rw [Finset.sum_comm]

theorem hessian_eq_fiber_form (v : Phase 160) :
    hessianForm graph phase v =
      FiberHessian.form c1 c2 c3 (fun p : Vertex => v (labels p)) := by
  let w : Vertex → ℝ := fun p => v (labels p)
  have hb0 : FiberHessian.block w 0 = 2 * FiberHessian.clique w := by
    simp [FiberHessian.block, FiberHessian.clique]
  have hb15 : FiberHessian.block w 15 = FiberHessian.block w 1 := by
    change FiberHessian.block w (-1) = FiberHessian.block w 1
    exact FiberHessian.block_neg w 1
  have hb14 : FiberHessian.block w 14 = FiberHessian.block w 2 := by
    change FiberHessian.block w (-2) = FiberHessian.block w 2
    exact FiberHessian.block_neg w 2
  have hb13 : FiberHessian.block w 13 = FiberHessian.block w 3 := by
    change FiberHessian.block w (-3) = FiberHessian.block w 3
    exact FiberHessian.block_neg w 3
  have hb11 : FiberHessian.block w 11 = FiberHessian.block w 5 := by
    change FiberHessian.block w (-5) = FiberHessian.block w 5
    exact FiberHessian.block_neg w 5
  have hm11 : FiberHessian.matching w 11 = FiberHessian.matching w 5 := by
    change FiberHessian.matching w (-5) = FiberHessian.matching w 5
    exact FiberHessian.matching_neg w 5
  rw [hessian_step_sum]
  change (1/2 : ℝ) * (∑ k : Fin 16, stepForm w k) = FiberHessian.form c1 c2 c3 w
  have htable (k : Fin 16) : stepForm w k =
      (![FiberHessian.block w 0,
        c1 * FiberHessian.block w 1, c2 * FiberHessian.block w 2,
        c3 * FiberHessian.block w 3, 0,
        -c3 * (FiberHessian.block w 5 - FiberHessian.matching w 5),
        0, 0, 0, 0, 0,
        -c3 * (FiberHessian.block w 11 - FiberHessian.matching w 11),
        0, c3 * FiberHessian.block w 13, c2 * FiberHessian.block w 14,
        c1 * FiberHessian.block w 15] : Fin 16 → ℝ) k := by
    fin_cases k
    · change stepForm w 0 = _
      rw [stepForm_zero]
      rfl
    · change stepForm w 1 = _
      rw [stepForm_full w 1 (by decide)]
      change c1 * FiberHessian.block w 1 = _
      rfl
    · change stepForm w 2 = _
      rw [stepForm_full w 2 (by decide)]
      change c2 * FiberHessian.block w 2 = _
      rfl
    · change stepForm w 3 = _
      rw [stepForm_full w 3 (by decide)]
      change c3 * FiberHessian.block w 3 = _
      rfl
    · change stepForm w 4 = _
      rw [stepForm_full w 4 (by decide)]
      change 0 * FiberHessian.block w 4 = _
      exact zero_mul _
    · change stepForm w 5 = _
      rw [stepForm_boundary w 5 (by decide) (by decide) (by decide)]
      rfl
    · change stepForm w 6 = _
      rw [stepForm_other w 6 (by decide) (by decide) (by decide)]
      rfl
    · change stepForm w 7 = _
      rw [stepForm_other w 7 (by decide) (by decide) (by decide)]
      rfl
    · change stepForm w 8 = _
      rw [stepForm_other w 8 (by decide) (by decide) (by decide)]
      rfl
    · change stepForm w 9 = _
      rw [stepForm_other w 9 (by decide) (by decide) (by decide)]
      rfl
    · change stepForm w 10 = _
      rw [stepForm_other w 10 (by decide) (by decide) (by decide)]
      rfl
    · change stepForm w 11 = _
      rw [stepForm_boundary w 11 (by decide) (by decide) (by decide)]
      rfl
    · change stepForm w 12 = _
      rw [stepForm_full w 12 (by decide)]
      change 0 * FiberHessian.block w 12 = _
      exact zero_mul _
    · change stepForm w 13 = _
      rw [stepForm_full w 13 (by decide)]
      change c3 * FiberHessian.block w 13 = _
      rfl
    · change stepForm w 14 = _
      rw [stepForm_full w 14 (by decide)]
      change c2 * FiberHessian.block w 14 = _
      rfl
    · change stepForm w 15 = _
      rw [stepForm_full w 15 (by decide)]
      change c1 * FiberHessian.block w 15 = _
      rfl
  simp_rw [htable]
  simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.sum_univ_zero, add_zero, zero_add]
  rw [hb0, hb15, hb14, hb13, hb11, hm11]
  unfold FiberHessian.form
  ring

#print axioms hessian_eq_fiber_form

end KuramotoCore.Circulant16
