import WeakMainSoft

open scoped BigOperators

namespace KuramotoCore.Round12.WeakStray

open TinyTrial QuarterKernel PhysicalDual

theorem quarter_soft_pair_bounds (a b : Fin 4) (d : ℝ) (hc : 0≤Real.cos d) :
    (QuarterSupport.pairCos a b*Real.cos d-QuarterSupport.pairSin a b*Real.sin d)*
        (QuarterSupport.quarterCos a-QuarterSupport.quarterCos b)^2≤
      (if adjacent a b then QuarterSupport.pairCos a b*Real.cos d-
        QuarterSupport.pairSin a b*Real.sin d else 0) ∧
    (QuarterSupport.pairCos a b*Real.cos d-QuarterSupport.pairSin a b*Real.sin d)*
        (QuarterSupport.quarterSin a-QuarterSupport.quarterSin b)^2≤
      (if adjacent a b then QuarterSupport.pairCos a b*Real.cos d-
        QuarterSupport.pairSin a b*Real.sin d else 0) := by
  fin_cases a <;> fin_cases b <;>
    norm_num [adjacent,QuarterSupport.pairCos,QuarterSupport.pairSin,
      QuarterSupport.quarterCos,QuarterSupport.quarterSin] <;>
    nlinarith only [hc]

theorem restricted_soft_le_adjacent {n : ℕ} (G : Graph n) (θ : Phase n)
    (B : Finset (Fin n)) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a∈B,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (hu : ∀ a∈B,|u a|≤1/2) (f : Fin 4 → ℝ)
    (hf : f=QuarterSupport.quarterCos ∨ f=QuarterSupport.quarterSin) :
    restrictedQuadratic G θ B (fun a=>f (j a))≤restrictedAdjacent G θ B j := by
  let θ' : Phase n := fun a=>α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ)
  have hp (a b : Fin n) (ha : a∈B) (hb : b∈B) :
      Projective.closedEdge G a b*Real.cos (θ a-θ b)*(f (j a)-f (j b))^2≤
      if adjacent (j a) (j b) then Projective.closedEdge G a b*Real.cos (θ a-θ b) else 0 := by
    have hd := (abs_sub (u a) (u b)).trans (add_le_add (hu a ha) (hu b hb))
    have hc : 0≤Real.cos (u a-u b) := by
      apply Real.cos_nonneg_of_mem_Icc
      constructor <;> linarith [Real.pi_gt_three,(abs_le.mp hd).1,(abs_le.mp hd).2]
    have hh := quarter_soft_pair_bounds (j a) (j b) (u a-u b) hc
    have hpair := (pair_trig_of_lifts θ' α j m u (fun _=>rfl) a b).1
    have hea : θ' a=θ a := (hθ a ha).symm
    have heb : θ' b=θ b := (hθ b hb).symm
    rw [hea,heb] at hpair
    have hF : Real.cos (θ a-θ b)*(f (j a)-f (j b))^2≤
        if adjacent (j a) (j b) then Real.cos (θ a-θ b) else 0 := by
      rw [hpair]
      rcases hf with rfl|rfl
      · exact hh.1
      · exact hh.2
    have hmul := mul_le_mul_of_nonneg_left hF (Projective.closedEdge_nonneg G a b)
    simpa only [mul_ite,mul_zero,mul_assoc] using hmul
  have hsum := Finset.sum_le_sum (fun a ha=>Finset.sum_le_sum (fun b hb=>hp a b ha hb))
  unfold restrictedQuadratic restrictedAdjacent
  exact mul_le_mul_of_nonneg_left hsum (by norm_num)

theorem localMinimum_restricted_soft_upper {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (B : Finset (Fin n))
    (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a∈B,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (ε : ℝ) (hε : 0≤ε) (hsmall : ε≤1/2) (hu : ∀ a∈B,|u a|≤ε)
    (f : Fin 4 → ℝ) (hf : f=QuarterSupport.quarterCos ∨ f=QuarterSupport.quarterSin) :
    restrictedQuadratic G θ B (fun a=>f (j a))≤restrictedSameEnergy G B j u+
      ε*(∑ a∈B,∑ b∈B,(u a-u b)^2)+((outside B).card : ℝ)*(∑ a∈B,|u a|) := by
  exact (restricted_soft_le_adjacent G θ B α j m u hθ
    (fun a ha=>(hu a ha).trans hsmall) f hf).trans
    (localMinimum_restricted_adjacent_upper G h B α j m u hθ ε hε hsmall hu)

end KuramotoCore.Round12.WeakStray

#print axioms KuramotoCore.Round12.WeakStray.localMinimum_restricted_soft_upper
