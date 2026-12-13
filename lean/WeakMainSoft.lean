import PhysicalStrayGeneral
import QuarterSoftDiagonal

open scoped BigOperators

namespace KuramotoCore.Round12.WeakStray

open TinyTrial QuarterKernel Projective PhysicalDual

noncomputable def restrictedAdjacent {n : ℕ} (G : Graph n) (θ : Phase n)
    (B : Finset (Fin n)) (j : Fin n → Fin 4) : ℝ :=
  (1/2:ℝ)*∑ a∈B,∑ b∈B,if adjacent (j a) (j b) then Projective.closedEdge G a b*Real.cos (θ a-θ b) else 0

noncomputable def restrictedSameEnergy {n : ℕ} (G : Graph n)
    (B : Finset (Fin n)) (j : Fin n → Fin 4) (u : Phase n) : ℝ :=
  (1/2:ℝ)*∑ a∈B,∑ b∈B,if j a=j b then Projective.closedEdge G a b*(u a-u b)^2 else 0

theorem restricted_force_pairing_identity {n : ℕ} (G : Graph n) (θ u : Phase n)
    (B : Finset (Fin n)) :
    (1/2:ℝ)*(∑ a∈B,∑ b∈B,Projective.closedEdge G a b*Real.sin (θ a-θ b)*(u a-u b))=
      ∑ a∈B,u a*restrictedForce G θ B a := by
  classical
  let K := fun a b=>if a∈B ∧ b∈B then Projective.closedEdge G a b*Real.sin (θ a-θ b) else 0
  have hK : ∀ a b,K b a= -K a b := by
    intro a b
    dsimp only [K]
    rw [Projective.closedEdge_symm G b a,show θ b-θ a= -(θ a-θ b) by ring,Real.sin_neg]
    by_cases ha : a∈B <;> by_cases hb : b∈B <;> simp [ha,hb]
  have hh := skew_difference_sum K hK u
  simpa [K,restrictedForce,ite_and,ite_mul,mul_ite,
    Finset.sum_ite_irrel,Finset.sum_ite_mem] using hh

/-- Restricted stationarity is retained as a signed pairing before bounding it.
The resulting boundary error is strayCount times the main phase L1 norm. -/
theorem localMinimum_restricted_adjacent_upper {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (B : Finset (Fin n))
    (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a∈B,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (ε : ℝ) (hε : 0≤ε) (hsmall : ε≤1/2) (hu : ∀ a∈B,|u a|≤ε) :
    restrictedAdjacent G θ B j≤restrictedSameEnergy G B j u+
      ε*(∑ a∈B,∑ b∈B,(u a-u b)^2)+((outside B).card : ℝ)*(∑ a∈B,|u a|) := by
  let θ' : Phase n := fun a=>α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ)
  have hp (a b : Fin n) (ha : a∈B) (hb : b∈B) :
      (if adjacent (j a) (j b) then Projective.closedEdge G a b*Real.cos (θ a-θ b) else 0)+
        Projective.closedEdge G a b*Real.sin (θ a-θ b)*(u a-u b)≤
      (if j a=j b then Projective.closedEdge G a b*(u a-u b)^2 else 0)+2*ε*(u a-u b)^2 := by
    obtain ⟨hc,hs⟩ := pair_trig_of_lifts θ' α j m u (fun _=>rfl) a b
    have hea : θ' a=θ a := (hθ a ha).symm
    have heb : θ' b=θ b := (hθ b hb).symm
    rw [hea,heb] at hc hs
    have ht := corrected_quarter_adjacent_cost (j a) (j b) (u a-u b) ε hε hsmall
      ((abs_sub (u a) (u b)).trans (by linarith only [hu a ha,hu b hb]))
    have hm := mul_le_mul_of_nonneg_left ht (Projective.closedEdge_nonneg G a b)
    have he := mul_le_mul_of_nonneg_left (Projective.closedEdge_le_one G a b)
      (show 0≤2*ε*(u a-u b)^2 by positivity)
    rw [hc,hs]
    split_ifs at * <;> nlinarith only [hm,he]
  have hsum := Finset.sum_le_sum (fun a ha=>Finset.sum_le_sum (fun b hb=>hp a b ha hb))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hsum
  have hforce := restricted_force_pairing_identity G θ u B
  have hbound := (abs_le.mp (localMinimum_restricted_force_pairing G h B u)).1
  unfold restrictedAdjacent restrictedSameEnergy
  linarith only [hsum,hforce,hbound]

end KuramotoCore.Round12.WeakStray

#print axioms KuramotoCore.Round12.WeakStray.localMinimum_restricted_adjacent_upper
