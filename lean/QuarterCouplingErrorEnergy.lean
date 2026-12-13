import QuarterCouplingTaylor

open scoped BigOperators

namespace KuramotoCore.QuarterRepair

open Round12.TinyTrial QuarterKernel

theorem bounded_row_error_energy {n : ℕ} (B : Finset (Fin n)) (u O R : Phase n)
    (ε : ℝ) (hε : 0≤ε) (hsmall : ε≤1) (hO : ∀ a,0≤O a)
    (hrow : ∀ a∈B,O a≤ε*(n : ℝ))
    (hsum : (∑ a,O a)≤3*(n : ℝ)*variance Finset.univ u)
    (hR : ∀ a∈B,|R a|≤2*O a+2*ε*((n : ℝ)*|u a|+∑ b,|u b|)) :
    variance B R≤56*ε*(n : ℝ)^2*variance Finset.univ u := by
  let U := ∑ a,|u a|
  let A := fun a => (n : ℝ)*|u a|+U
  have hn : (0 : ℝ)≤n := Nat.cast_nonneg n
  have hU : 0≤U := Finset.sum_nonneg (fun a _ => abs_nonneg _)
  have hV : 0≤variance Finset.univ u := Finset.sum_nonneg (fun a _ => sq_nonneg _)
  have hA (a : Fin n) : 0≤A a := by dsimp [A]; positivity
  have hUsq : U^2≤(n : ℝ)*variance Finset.univ u := abs_sum_sq_le_variance Finset.univ u
  have hOp (a : Fin n) (ha : a∈B) : (O a)^2≤ε*(n : ℝ)*O a := by
    have hh := mul_le_mul_of_nonneg_right (hrow a ha) (hO a)
    nlinarith only [hh]
  have hOB : (∑ a∈B,O a)≤∑ a,O a :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) (fun a _ _ => hO a)
  have hOs : (∑ a∈B,(O a)^2)≤3*ε*(n : ℝ)^2*variance Finset.univ u := by
    have hh := Finset.sum_le_sum (fun a ha => hOp a ha)
    simp only [← Finset.mul_sum] at hh
    have hm := mul_le_mul_of_nonneg_left (hOB.trans hsum) (show 0≤ε*(n : ℝ) by positivity)
    nlinarith only [hh,hm]
  have hAp (a : Fin n) : (A a)^2≤2*(n : ℝ)^2*(u a)^2+2*U^2 := by
    have hh := sq_nonneg ((n : ℝ)*|u a|-U)
    have he : |u a|^2=(u a)^2 := sq_abs _
    dsimp [A]
    nlinarith only [hh,he]
  have hAs : (∑ a∈B,(A a)^2)≤4*(n : ℝ)^2*variance Finset.univ u := by
    have hsub : (∑ a∈B,(A a)^2)≤∑ a,(A a)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) (fun a _ _ => sq_nonneg _)
    have hh := Finset.sum_le_sum (fun a (_ : a∈(Finset.univ : Finset (Fin n))) => hAp a)
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    have hm := mul_le_mul_of_nonneg_left hUsq hn
    change _≤2*(n : ℝ)^2*variance Finset.univ u+2*((n : ℝ)*U^2) at hh
    nlinarith only [hsub,hh,hm]
  have hRp (a : Fin n) (ha : a∈B) : (R a)^2≤8*(O a)^2+8*ε^2*(A a)^2 := by
    have hOa := hO a
    have hAa := hA a
    have hh := (sq_le_sq₀ (abs_nonneg (R a))
      (show 0≤2*O a+2*ε*A a by positivity)).mpr (hR a ha)
    rw [sq_abs] at hh
    nlinarith only [hh,sq_nonneg (2*O a-2*ε*A a)]
  have hRs := Finset.sum_le_sum (fun a ha => hRp a ha)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hRs
  have hAm := mul_le_mul_of_nonneg_left hAs (sq_nonneg ε)
  have hε2 : ε^2≤ε := by nlinarith only [hsmall,hε,mul_nonneg hε (sub_nonneg.mpr hsmall)]
  have hVm := mul_le_mul_of_nonneg_right hε2 (show 0≤(n : ℝ)^2*variance Finset.univ u by positivity)
  change variance B R≤_ at hRs
  nlinarith only [hRs,hOs,hAm,hVm]

theorem physical_soft_taylor_energy {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (ε : ℝ) (hε : 0≤ε) (hsmall : ε≤1/50) (hu : ∀ a,|u a|≤ε)
    (s : Fin 4 → ℝ)
    (hs : ∀ a b d,|d|≤2*ε→
      |(QuarterSupport.pairCos a b*Real.cos d-QuarterSupport.pairSin a b*Real.sin d+
        QuarterSupport.pairSin a b*d)*(s a-s b)|≤
        (if b=a+2 then (2 : ℝ) else 0)+2*ε*|d|) :
    variance (oppositeGoodSet G j ε)
      (fun a => softPhysicalRow G θ j s a-softLinearRow (edge G) j u s a)≤
      56*ε*(n : ℝ)^2*variance Finset.univ u := by
  apply bounded_row_error_energy (oppositeGoodSet G j ε) u (fullOppositeRow G j) _
    ε hε (by linarith only [hsmall]) (fullOppositeRow_nonneg G j)
    (oppositeGoodSet_row G j ε)
  · exact localMinimum_oppositeCount_le_variance G h α j m u hθ (fun a => (hu a).trans hsmall)
  · intro a _ha
    exact soft_row_taylor_bound G θ α j m u hθ ε hε hu s hs a

theorem physical_two_soft_taylor_energies {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (ε : ℝ) (hε : 0≤ε) (hsmall : ε≤1/50) (hu : ∀ a,|u a|≤ε) :
    variance (oppositeGoodSet G j ε)
      (fun a => softPhysicalRow G θ j QuarterSupport.quarterCos a-
        softLinearRow (edge G) j u QuarterSupport.quarterCos a)≤
      56*ε*(n : ℝ)^2*variance Finset.univ u ∧
    variance (oppositeGoodSet G j ε)
      (fun a => softPhysicalRow G θ j QuarterSupport.quarterSin a-
        softLinearRow (edge G) j u QuarterSupport.quarterSin a)≤
      56*ε*(n : ℝ)^2*variance Finset.univ u := by
  constructor
  · exact physical_soft_taylor_energy G h α j m u hθ ε hε hsmall hu _
      (fun a b d hd => cosine_soft_taylor_error a b d ε hε (by linarith only [hsmall]) hd)
  · exact physical_soft_taylor_energy G h α j m u hθ ε hε hsmall hu _
      (fun a b d hd => sine_soft_taylor_error a b d ε hε (by linarith only [hsmall]) hd)

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.physical_two_soft_taylor_energies
