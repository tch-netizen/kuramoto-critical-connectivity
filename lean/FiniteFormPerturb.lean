import FiniteQuadraticGap

open scoped BigOperators
open Filter Topology

namespace KuramotoCore.FiniteQuadraticGap

theorem eventually_positive {I : Type*} [Fintype I] [DecidableEq I]
    (Q : ℝ→(I→ℝ)→ℝ)
    (hcont : ∀ y, ContinuousAt (fun z : ℝ×(I→ℝ) => Q z.1 z.2) (0,y))
    (hhom : ∀ (h r : ℝ) (y : I→ℝ), Q h (fun i => r*y i)=r^2*Q h y)
    (hpos : ∀ y : I→ℝ, (∃ i, y i≠0) → 0 < Q 0 y) :
    ∀ᶠ h in 𝓝 (0:ℝ), ∀ y : I→ℝ, (∃ i, y i≠0) → 0 < Q h y := by
  let K : Set (I→ℝ) := {y | (∑ i, (y i)^2)=1}
  have hsum : Continuous (fun y : I→ℝ => ∑ i, (y i)^2) := by
    apply continuous_finset_sum
    intro i hi
    exact (continuous_apply i).pow 2
  have hclosed : IsClosed K := isClosed_eq hsum continuous_const
  have hsub : K ⊆ Metric.closedBall (0 : I→ℝ) 1 := by
    intro y hy
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    have hi : (y i)^2≤1 := by
      rw [← hy]
      exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> nlinarith [sq_nonneg (y i+1),sq_nonneg (y i-1)]
  have hcompact : IsCompact K := (isCompact_closedBall (0 : I→ℝ) 1).of_isClosed_subset hclosed hsub
  have he : ∀ᶠ h in 𝓝 (0:ℝ), ∀ y∈K, 0 < Q h y := by
    apply hcompact.eventually_forall_of_forall_eventually
    intro y hy
    have hn : ∃ i, y i≠0 := by
      by_contra hn
      push_neg at hn
      have he : (∑ i, (y i)^2)=0 := by simp [hn]
      change (∑ i, (y i)^2)=1 at hy
      rw [he] at hy
      norm_num at hy
    exact (hcont y).eventually (lt_mem_nhds (hpos y hn))
  filter_upwards [he] with h hh y hy
  let T : ℝ := ∑ i, (y i)^2
  have hT : 0 < T := by
    obtain ⟨i,hi⟩ := hy
    have hle : (y i)^2≤T := Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi) hle
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  let x : I→ℝ := fun i => y i/Real.sqrt T
  have hx : x∈K := by
    change (∑ i, (y i/Real.sqrt T)^2)=1
    simp_rw [div_pow]
    rw [← Finset.sum_div,Real.sq_sqrt hT.le]
    exact div_self hT.ne'
  have hr : (fun i => Real.sqrt T*x i)=y := by
    funext i
    dsimp [x]
    field_simp
  have hscale := hhom h (Real.sqrt T) x
  rw [hr,Real.sq_sqrt hT.le] at hscale
  rw [hscale]
  exact mul_pos hT (hh x hx)

end KuramotoCore.FiniteQuadraticGap

#print axioms KuramotoCore.FiniteQuadraticGap.eventually_positive
