import QuarterCouplingErrorEnergy

open scoped BigOperators

namespace KuramotoCore.QuarterRepair

open Round12.TinyTrial QuarterKernel

theorem physical_coupling_eq_rows {n : ℕ} (G : Graph n) (θ : Phase n)
    (j : Fin n → Fin 4) (s : Fin 4 → ℝ) (v : Phase n) :
    physicalCoupling G θ (fun a => s (j a)) v=∑ a,v a*softPhysicalRow G θ j s a := by
  let K := fun a b => edge G a b*Real.cos (θ a-θ b)*(s (j a)-s (j b))
  have hK : ∀ a b,K b a= -K a b := by
    intro a b
    dsimp [K]
    rw [edge_symm G b a,show θ b-θ a= -(θ a-θ b) by ring,Real.cos_neg]
    ring
  exact skew_difference_sum K hK v

theorem physical_coupling_eq_retained_rows {n : ℕ} (G : Graph n) (θ : Phase n)
    (B : Finset (Fin n)) (j : Fin n → Fin 4) (s : Fin 4 → ℝ) (v : Phase n)
    (hv : ∀ a,a∉B→v a=0) :
    physicalCoupling G θ (fun a => s (j a)) v=∑ a∈B,v a*softPhysicalRow G θ j s a := by
  rw [physical_coupling_eq_rows]
  symm
  apply Finset.sum_subset (Finset.subset_univ B)
  intro a _ha hb
  rw [hv a hb,zero_mul]

/-- Actual finite coupling differs from the graph's first-order quarter
coupling by a controlled L2 error. The original graph has not yet been repaired. -/
theorem physical_linear_coupling_error {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (ε : ℝ) (hε : 0≤ε) (hsmall : ε≤1/50) (hu : ∀ a,|u a|≤ε)
    (s : Fin 4 → ℝ)
    (hs : ∀ a b d,|d|≤2*ε→
      |(QuarterSupport.pairCos a b*Real.cos d-QuarterSupport.pairSin a b*Real.sin d+
        QuarterSupport.pairSin a b*d)*(s a-s b)|≤
        (if b=a+2 then (2 : ℝ) else 0)+2*ε*|d|)
    (v : Phase n) (hv : ∀ a,a∉oppositeGoodSet G j ε→v a=0) :
    (physicalCoupling G θ (fun a => s (j a)) v-
      ∑ a∈oppositeGoodSet G j ε,v a*softLinearRow (edge G) j u s a)^2≤
      56*ε*(n : ℝ)^2*variance Finset.univ u*variance Finset.univ v := by
  let B := oppositeGoodSet G j ε
  let R := fun a => softPhysicalRow G θ j s a-softLinearRow (edge G) j u s a
  have he : physicalCoupling G θ (fun a => s (j a)) v-
      (∑ a∈B,v a*softLinearRow (edge G) j u s a)=∑ a∈B,R a*v a := by
    rw [physical_coupling_eq_retained_rows G θ B j s v hv,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _ha
    dsimp [R]
    ring
  rw [he]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq B R v
  have hr := physical_soft_taylor_energy G h α j m u hθ ε hε hsmall hu s hs
  have hm := mul_le_mul_of_nonneg_right hr
    (show 0≤variance B v from Finset.sum_nonneg (fun a _ => sq_nonneg _))
  change _≤variance B R*variance B v at hc
  have hh := hc.trans hm
  rw [supported_variance_eq B v hv] at hh
  exact hh

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.physical_linear_coupling_error
