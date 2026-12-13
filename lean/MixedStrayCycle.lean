import QuarterPhysicalQuotient
import QuarterTrimError

open scoped BigOperators
namespace KuramotoCore.Round12.WeakStray
open TinyTrial QuarterKernel QuarterRepair

/-- Removing every pair touching a stray leaves a nonpositive opposite
quarter block. The estimate refers to the original graph and full labels. -/
theorem weak_opposite_curvature {n : ℕ} (G : Graph n) (θ : Phase n)
    (α : ℝ) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (hu : ∀ a∈B,|u a|≤1/50) (l : Fin 4) :
    quarterCurvature G θ j l (l+2)≤2*(n : ℝ)*((outside B).card : ℝ) := by
  classical
  let f := fun a b => if j a=l ∧ j b=l+2 then edge G a b*Real.cos (θ a-θ b) else 0
  have hf (a b : Fin n) : |f a b|≤1 := by
    dsimp [f]
    split_ifs
    · rw [abs_mul,abs_of_nonneg (edge_nonneg G a b)]
      exact (mul_le_mul (edge_le_one G a b) (Real.abs_cos_le_one _)
        (abs_nonneg _) (by norm_num)).trans (by norm_num)
    · norm_num
  have he : (∑ a,∑ b,f a b)=quarterCurvature G θ j l (l+2) := by
    unfold quarterCurvature quarterSet
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _ha
    by_cases hj : j a=l <;> simp [f,hj]
  have hmain : (∑ a∈B,∑ b∈B,f a b)≤0 := by
    apply Finset.sum_nonpos
    intro a ha
    apply Finset.sum_nonpos
    intro b hb
    dsimp only [f]
    split_ifs with hj
    · have hc := (pair_trig_of_lifts θ α j m u hθ a b).1
      rw [hj.1,hj.2] at hc
      have ht : QuarterSupport.pairCos l (l+2)= -1 ∧ QuarterSupport.pairSin l (l+2)=0 := by
        fin_cases l <;> norm_num [QuarterSupport.pairCos,QuarterSupport.pairSin,
          QuarterSupport.quarterCos,QuarterSupport.quarterSin,Fin.add_def]
        constructor <;> rfl
      rw [ht.1,ht.2] at hc
      have hd := (abs_sub (u a) (u b)).trans (add_le_add (hu a ha) (hu b hb))
      have ht' := QuarterOffsets.cos_difference_le (u a-u b) 0
      simp only [Real.cos_zero,sub_zero] at ht'
      have hp := (abs_le.mp (ht'.trans hd)).1
      apply mul_nonpos_of_nonneg_of_nonpos (edge_nonneg G a b)
      nlinarith only [hc,hp]
    · exact le_rfl
  have htrim := (abs_le.mp (restricted_pair_error B f 1 (by norm_num) hf)).2
  rw [he] at htrim
  linarith only [htrim,hmain]

/-- The difference between the adjacent and opposite square sums is the
square of the alternating sum. A single common shift L therefore suffices. -/
theorem weak_cycle_shift_bound (g0 g1 g2 g3 p q L v0 v1 v2 v3 : ℝ)
    (h : 0≤fourCycleForm g0 g1 g2 g3 v0 v1 v2 v3+p*(v0-v2)^2+q*(v1-v3)^2)
    (hp : p≤L) (hq : q≤L) (hL : 0≤L) :
    0≤fourCycleForm (g0+L) (g1+L) (g2+L) (g3+L) v0 v1 v2 v3 := by
  have h0 := mul_le_mul_of_nonneg_right hp (sq_nonneg (v0-v2))
  have h1 := mul_le_mul_of_nonneg_right hq (sq_nonneg (v1-v3))
  have h2 := mul_nonneg hL (sq_nonneg (v0-v1+v2-v3))
  unfold fourCycleForm at h ⊢
  nlinarith only [h,h0,h1,h2]

theorem weak_cycle_psd_shift {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (α : ℝ) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (hu : ∀ a∈B,|u a|≤1/50)
    (L : ℝ) (hL : 2*(n : ℝ)*((outside B).card : ℝ)≤L) :
    ∀ v0 v1 v2 v3,0≤fourCycleForm
      (quarterCurvature G θ j 0 1+L)
      (quarterCurvature G θ j 1 2+L)
      (quarterCurvature G θ j 2 3+L)
      (quarterCurvature G θ j 3 0+L) v0 v1 v2 v3 := by
  intro v0 v1 v2 v3
  let v : Fin 4 → ℝ := ![v0,v1,v2,v3]
  have hh := localMinimum_hessian_nonneg G h (fun a => v (j a))
  rw [hessian_quarter_quotient,four_quotient_identity _ (quarterCurvature_symm G θ j)] at hh
  have h02 := (weak_opposite_curvature G θ α B j m u hθ hu 0).trans hL
  have h13 := (weak_opposite_curvature G θ α B j m u hθ hu 1).trans hL
  have hL0 : 0≤L := le_trans (by positivity) hL
  exact weak_cycle_shift_bound _ _ _ _ _ _ L _ _ _ _ hh h02 h13 hL0

theorem weak_cycle_psd {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (α : ℝ) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (hu : ∀ a∈B,|u a|≤1/50) :
    ∀ v0 v1 v2 v3,0≤fourCycleForm
      (quarterCurvature G θ j 0 1+4*(n : ℝ)*((outside B).card : ℝ))
      (quarterCurvature G θ j 1 2+4*(n : ℝ)*((outside B).card : ℝ))
      (quarterCurvature G θ j 2 3+4*(n : ℝ)*((outside B).card : ℝ))
      (quarterCurvature G θ j 3 0+4*(n : ℝ)*((outside B).card : ℝ)) v0 v1 v2 v3 := by
  apply weak_cycle_psd_shift G h α B j m u hθ hu
  have hp : 0≤(n : ℝ)*((outside B).card : ℝ) := by positivity
  linarith only [hp]

end KuramotoCore.Round12.WeakStray
#print axioms KuramotoCore.Round12.WeakStray.weak_opposite_curvature
#print axioms KuramotoCore.Round12.WeakStray.weak_cycle_psd
