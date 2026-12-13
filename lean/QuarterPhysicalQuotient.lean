import QuarterCycleQuantitative
import NearQuarterTorque

open scoped BigOperators

namespace KuramotoCore.QuarterKernel

open Round12.TinyTrial

noncomputable def quarterCurvature {n : ℕ} (G : Graph n) (θ : Phase n)
    (j : Fin n → Fin 4) (l k : Fin 4) : ℝ :=
  ∑ a ∈ quarterSet j l,∑ b ∈ quarterSet j k,edge G a b*Real.cos (θ a-θ b)

theorem quarterCurvature_symm {n : ℕ} (G : Graph n) (θ : Phase n)
    (j : Fin n → Fin 4) (l k : Fin 4) : quarterCurvature G θ j l k=quarterCurvature G θ j k l := by
  unfold quarterCurvature
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro a ha
  rw [edge_symm G b a,show θ b-θ a= -(θ a-θ b) by ring,Real.cos_neg]

theorem quarter_grouped_sum {n : ℕ} (j : Fin n → Fin 4) (f : Phase n) :
    (∑ l,∑ a ∈ quarterSet j l,f a)=∑ a,f a := by
  classical
  simp only [quarterSet,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem quarter_grouped_pair_sum {n : ℕ} (j : Fin n → Fin 4)
    (f : Fin 4 → Fin 4 → Fin n → Fin n → ℝ) :
    (∑ a,∑ b,f (j a) (j b) a b)=
      ∑ l,∑ k,∑ a ∈ quarterSet j l,∑ b ∈ quarterSet j k,f l k a b := by
  classical
  rw [← quarter_grouped_sum j]
  apply Finset.sum_congr rfl
  intro l hl
  have he (a : Fin n) : (∑ b,f (j a) (j b) a b)=
      ∑ k,∑ b ∈ quarterSet j k,f (j a) (j b) a b := (quarter_grouped_sum j _).symm
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [(Finset.mem_filter.mp ha).2,(Finset.mem_filter.mp hb).2]

theorem hessian_quarter_quotient {n : ℕ} (G : Graph n) (θ : Phase n)
    (j : Fin n → Fin 4) (v : Fin 4 → ℝ) :
    hessianForm G θ (fun a => v (j a))=
      (1/2 : ℝ)*∑ l,∑ k,quarterCurvature G θ j l k*(v l-v k)^2 := by
  classical
  rw [hessian_eq_half_ordered_sum]
  have he : (∑ a,∑ b,(if G.Adj a b then Real.cos (θ a-θ b)*(v (j a)-v (j b))^2 else 0))=
      ∑ a,∑ b,edge G a b*Real.cos (θ a-θ b)*(v (j a)-v (j b))^2 := by
    simp only [edge,ite_mul,one_mul,zero_mul]
  change (1/2 : ℝ)*(∑ a,∑ b,(if G.Adj a b then Real.cos (θ a-θ b)*(v (j a)-v (j b))^2 else 0))=_
  rw [he,quarter_grouped_pair_sum j (fun l k a b => edge G a b*Real.cos (θ a-θ b)*(v l-v k)^2)]
  simp only [← Finset.sum_mul,quarterCurvature]

theorem fin4_quotient_sum (f : Fin 4 → ℝ) : (∑ l,f l)=f 0+f 1+f 2+f 3 := by
  simp only [Fin.sum_univ_succ]
  change f 0+(f 1+(f 2+(f 3+0)))=f 0+f 1+f 2+f 3
  ring

theorem four_quotient_identity (C : Fin 4 → Fin 4 → ℝ)
    (hC : ∀ l k,C l k=C k l) (v : Fin 4 → ℝ) :
    (1/2 : ℝ)*(∑ l,∑ k,C l k*(v l-v k)^2)=
      fourCycleForm (C 0 1) (C 1 2) (C 2 3) (C 3 0) (v 0) (v 1) (v 2) (v 3)+
        C 0 2*(v 0-v 2)^2+C 1 3*(v 1-v 3)^2 := by
  simp only [fin4_quotient_sum]
  rw [hC 1 0,hC 2 0,hC 3 0,hC 2 1,hC 3 1,hC 3 2]
  unfold fourCycleForm
  ring

theorem opposite_quarter_curvature_nonpos {n : ℕ} (G : Graph n) (θ : Phase n) (α : ℝ)
    (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (hu : ∀ a,|u a|≤1/50) (l : Fin 4) : quarterCurvature G θ j l (l+2)≤0 := by
  unfold quarterCurvature
  apply Finset.sum_nonpos
  intro a ha
  apply Finset.sum_nonpos
  intro b hb
  have hja := (Finset.mem_filter.mp ha).2
  have hjb := (Finset.mem_filter.mp hb).2
  have hc := (pair_trig_of_lifts θ α j m u hθ a b).1
  rw [hja,hjb] at hc
  have ht : QuarterSupport.pairCos l (l+2)= -1 ∧ QuarterSupport.pairSin l (l+2)=0 := by
    fin_cases l <;> norm_num [QuarterSupport.pairCos,QuarterSupport.pairSin,
      QuarterSupport.quarterCos,QuarterSupport.quarterSin,Fin.add_def]
    constructor <;> rfl
  rw [ht.1,ht.2] at hc
  have hd := (abs_sub (u a) (u b)).trans (add_le_add (hu a) (hu b))
  have he := Round12.QuarterOffsets.cos_difference_le (u a-u b) 0
  simp only [Real.cos_zero,sub_zero] at he
  have hp := (abs_le.mp (he.trans hd)).1
  apply mul_nonpos_of_nonneg_of_nonpos (edge_nonneg G a b)
  nlinarith only [hc,hp]

/-- Actual finite local minimality supplies the four-cycle PSD condition
used by quantitative weighted-mean control. All original vertices are kept
in the quotient, so no unaccounted boundary diagonal is introduced. -/
theorem physical_quarter_cycle_psd {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (hu : ∀ a,|u a|≤1/50) :
    ∀ v0 v1 v2 v3,0≤fourCycleForm
      (quarterCurvature G θ j 0 1) (quarterCurvature G θ j 1 2)
      (quarterCurvature G θ j 2 3) (quarterCurvature G θ j 3 0) v0 v1 v2 v3 := by
  intro v0 v1 v2 v3
  let v : Fin 4 → ℝ := ![v0,v1,v2,v3]
  have hh := localMinimum_hessian_nonneg G h (fun a => v (j a))
  rw [hessian_quarter_quotient,four_quotient_identity _ (quarterCurvature_symm G θ j)] at hh
  have h02 := opposite_quarter_curvature_nonpos G θ α j m u hθ hu 0
  have h13 := opposite_quarter_curvature_nonpos G θ α j m u hθ hu 1
  change quarterCurvature G θ j 0 2≤0 at h02
  change quarterCurvature G θ j 1 3≤0 at h13
  have hp02 := mul_nonpos_of_nonpos_of_nonneg h02 (sq_nonneg (v 0-v 2))
  have hp13 := mul_nonpos_of_nonpos_of_nonneg h13 (sq_nonneg (v 1-v 3))
  have hg : 0≤fourCycleForm
      (quarterCurvature G θ j 0 1) (quarterCurvature G θ j 1 2)
      (quarterCurvature G θ j 2 3) (quarterCurvature G θ j 3 0) (v 0) (v 1) (v 2) (v 3) := by
    linarith only [hh,hp02,hp13]
  exact hg

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.physical_quarter_cycle_psd
