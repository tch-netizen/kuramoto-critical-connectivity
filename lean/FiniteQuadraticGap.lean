import S7Template

open scoped BigOperators

namespace KuramotoCore.FiniteQuadraticGap

theorem exists_grounded_gap {I : Type*} [Fintype I] [DecidableEq I]
    (Q : (I→ℝ)→ℝ) (i0 : I) (hcont : Continuous Q)
    (hhom : ∀ (r : ℝ) (x : I→ℝ), Q (fun i => r*x i)=r^2*Q x)
    (hpos : ∀ x : I→ℝ, x i0=0 → 0<(∑ i, (x i)^2) → 0<Q x) :
    ∃ κ : ℝ, 0<κ ∧ ∀ x : I→ℝ, x i0=0 → κ*(∑ i, (x i)^2)≤Q x := by
  let K : Set (I→ℝ) := {x | x i0=0 ∧ (∑ i, (x i)^2)=1}
  have hsum : Continuous (fun x : I→ℝ => ∑ i, (x i)^2) := by
    apply continuous_finset_sum
    intro i hi
    exact (continuous_apply i).pow 2
  have hclosed : IsClosed K :=
    (isClosed_eq (continuous_apply i0) continuous_const).inter
      (isClosed_eq hsum continuous_const)
  have hsub : K ⊆ Metric.closedBall (0 : I→ℝ) 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    have hi : (x i)^2≤1 := by
      rw [← hx.2]
      exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (x i+1), sq_nonneg (x i-1)]
  have hcompact : IsCompact K := (isCompact_closedBall (0 : I→ℝ) 1).of_isClosed_subset hclosed hsub
  obtain ⟨κ,hκ,hbound⟩ := hcompact.exists_forall_le' hcont.continuousOn
    (show ∀ x∈K, (0:ℝ)<Q x from fun x hx => hpos x hx.1 (by rw [hx.2]; norm_num))
  refine ⟨κ,hκ,?_⟩
  intro x hx
  let T : ℝ := ∑ i, (x i)^2
  have hT : 0≤T := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases hT0 : T=0
  · have hx0 : x=0 := by
      funext i
      have hi : (x i)^2≤T := Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      change x i=0
      rw [hT0] at hi
      nlinarith [sq_nonneg (x i)]
    have hQ0 : Q 0=0 := by simpa using hhom 0 x
    change κ*T≤Q x
    rw [hT0,hx0,hQ0]
    simp
  · have hTp : 0<T := lt_of_le_of_ne hT (Ne.symm hT0)
    have hs : 0<Real.sqrt T := Real.sqrt_pos.2 hTp
    let y : I→ℝ := fun i => x i/Real.sqrt T
    have hy : y∈K := by
      constructor
      · simp [y,hx]
      · dsimp [y]
        simp_rw [div_pow]
        rw [← Finset.sum_div, Real.sq_sqrt hT]
        exact div_self hT0
    have hr : (fun i => Real.sqrt T*y i)=x := by
      funext i
      dsimp [y]
      field_simp
    have hscale := hhom (Real.sqrt T) y
    rw [hr, Real.sq_sqrt hT] at hscale
    have hb := mul_le_mul_of_nonneg_left (hbound y hy) hT
    change κ*T≤Q x
    rw [hscale]
    nlinarith only [hb]

end KuramotoCore.FiniteQuadraticGap

#print axioms KuramotoCore.FiniteQuadraticGap.exists_grounded_gap
