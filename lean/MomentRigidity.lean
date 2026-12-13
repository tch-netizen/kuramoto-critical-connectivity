import DenseMoments

open scoped BigOperators

namespace KuramotoCore

theorem orderNormSq_le_card_sq {n : ℕ} (θ : Phase n) :
    orderNormSq θ ≤ (n:ℝ)^2 := by
  rw [← sum_cos_sub_all]
  calc
    (∑ i : Fin n, ∑ j : Fin n, Real.cos (θ i-θ j)) ≤
        ∑ i : Fin n, ∑ j : Fin n, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact Real.cos_le_one _
    _ = _ := by simp; ring

theorem pair_defect_sum {n : ℕ} (θ : Phase n) :
    (∑ i : Fin n, ∑ j : Fin n, (1-Real.cos (θ i-θ j))) =
      (n:ℝ)^2-orderNormSq θ := by
  simp only [Finset.sum_sub_distrib]
  rw [sum_cos_sub_all]
  simp
  ring

theorem orderNormSq_eq_card_sq_iff {n : ℕ} (θ : Phase n) :
    orderNormSq θ = (n:ℝ)^2 ↔ Synchronous θ := by
  constructor
  · intro h i j
    have hz : (∑ i : Fin n, ∑ j : Fin n, (1-Real.cos (θ i-θ j))) = 0 := by
      rw [pair_defect_sum,h]
      ring
    have hf (i j : Fin n) : 0 ≤ 1-Real.cos (θ i-θ j) :=
      sub_nonneg.mpr (Real.cos_le_one _)
    have hi : (∑ j : Fin n, (1-Real.cos (θ i-θ j))) = 0 :=
      congrFun ((Fintype.sum_eq_zero_iff_of_nonneg (fun i =>
        Finset.sum_nonneg (fun j _ => hf i j))).mp hz) i
    have hij : 1-Real.cos (θ i-θ j) = 0 :=
      congrFun ((Fintype.sum_eq_zero_iff_of_nonneg (hf i)).mp hi) j
    obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp (by linarith : Real.cos (θ i-θ j)=1)
    exact ⟨k,by simpa [mul_comm] using hk.symm⟩
  · intro h
    have hc (i j : Fin n) : Real.cos (θ i-θ j) = 1 := by
      obtain ⟨k,hk⟩ := h i j
      rw [hk,mul_comm (2*Real.pi)]
      exact Real.cos_int_mul_two_pi k
    rw [← sum_cos_sub_all]
    simp only [hc,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring

theorem quarter_lifts_of_fourth_moment_max {n : ℕ} (θ : Phase n) (i0 : Fin n)
    (h : orderNormSq (fun i => 4*θ i) = (n:ℝ)^2) :
    ∀ i, ∃ k : ℤ, θ i = θ i0 + (Real.pi/2)*(k:ℝ) := by
  have hs := (orderNormSq_eq_card_sq_iff (fun i => 4*θ i)).mp h
  intro i
  obtain ⟨k,hk⟩ := hs i i0
  refine ⟨k,?_⟩
  dsimp at hk
  linarith

#print axioms orderNormSq_eq_card_sq_iff
#print axioms quarter_lifts_of_fourth_moment_max

end KuramotoCore
