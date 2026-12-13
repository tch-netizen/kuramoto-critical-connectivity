import TangentIntegral
import WeakMainRestriction

open scoped BigOperators
noncomputable section

namespace KuramotoCore.QuarterKernel.WeakTangent
open Round12.TinyTrial Round12.Projective Round12.PhysicalDual

variable {n : ℕ}

private theorem tangent_av_four (M : ℝ) (B : Finset (Fin n)) (j : Fin n → Fin 4)
    (f : Phase n) (l : Fin 4) :
    av M B f = av M (group B j l) f + av M (group B j (l+1)) f +
      av M (group B j (l+2)) f + av M (group B j (l+3)) f := by
  rw [← av_groups M B j f,← Equiv.sum_comp (Equiv.addLeft l)
    (fun k => av M (group B j k) f),Fin.sum_univ_four]
  simp only [Equiv.coe_addLeft,add_zero]

private theorem neighboring_trig (l : Fin 4) :
    QuarterSupport.pairSin l l=0 ∧ QuarterSupport.pairCos l l=1 ∧
    QuarterSupport.pairSin l (l+1)= -1 ∧ QuarterSupport.pairCos l (l+1)=0 ∧
    QuarterSupport.pairSin l (l+3)=1 ∧ QuarterSupport.pairCos l (l+3)=0 := by
  rw [show (3:Fin 4)=⟨3,by decide⟩ by rfl]
  fin_cases l <;> norm_num [QuarterSupport.pairSin,QuarterSupport.pairCos,
    QuarterSupport.quarterSin,QuarterSupport.quarterCos,Fin.add_def]

/-- The exact three-block force equation on the retained main set, with opposite
and exterior incidences charged in absolute value. -/
theorem tangent_force_row (M : ℝ) (hM : 0<M) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (B : Finset (Fin n)) (α : ℝ) (j : Fin n→Fin 4)
    (m : Fin n→ℤ) (t : Phase n)
    (hθ : ∀i,θ i=α+QuarterSupport.angle (j i)+t i+(2*Real.pi)*(m i : ℝ))
    (i : Fin n) :
    |av M (group B j (j i)) (fun v=>closedEdge G i v*Real.sin (t i-t v)) -
     av M (group B j (j i+1)) (fun v=>closedEdge G i v*Real.cos (t i-t v)) +
     av M (group B j (j i+3)) (fun v=>closedEdge G i v*Real.cos (t i-t v))| ≤
        oppRow M G B j i + externalMass M B := by
  let f : Phase n := fun v => closedEdge G i v*Real.sin (θ i-θ v)
  have hf : |av M B f|≤externalMass M B := by
    unfold externalMass av
    rw [abs_div,abs_of_pos hM]
    exact div_le_div_of_nonneg_right (localMinimum_restricted_force G h B i) hM.le
  have ho : |av M (group B j (j i+2)) f|≤oppRow M G B j i := by
    apply abs_av_le hM
    intro v _
    unfold f
    rw [abs_mul,abs_of_nonneg (closedEdge_nonneg G i v)]
    exact mul_le_of_le_one_right (closedEdge_nonneg G i v) (Real.abs_sin_le_one _)
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := neighboring_trig (j i)
  have he : av M (group B j (j i)) f =
      av M (group B j (j i)) (fun v=>closedEdge G i v*Real.sin (t i-t v)) := by
    apply av_congr
    intro v hv
    unfold f
    rw [(pair_trig_of_lifts θ α j m t hθ i v).2,(Finset.mem_filter.mp hv).2,h₀,h₁]
    ring
  have ha : av M (group B j (j i+1)) f =
      -av M (group B j (j i+1)) (fun v=>closedEdge G i v*Real.cos (t i-t v)) := by
    rw [← neg_one_mul,← mul_av]
    apply av_congr
    intro v hv
    unfold f
    rw [(pair_trig_of_lifts θ α j m t hθ i v).2,(Finset.mem_filter.mp hv).2,h₂,h₃]
    ring
  have hb : av M (group B j (j i+3)) f =
      av M (group B j (j i+3)) (fun v=>closedEdge G i v*Real.cos (t i-t v)) := by
    apply av_congr
    intro v hv
    unfold f
    rw [(pair_trig_of_lifts θ α j m t hθ i v).2,(Finset.mem_filter.mp hv).2,h₄,h₅]
    ring
  rw [tangent_av_four M B j f (j i),he,ha,hb] at hf
  rw [abs_le] at hf ho ⊢
  constructor <;> linarith only [hf.1,hf.2,ho.1,ho.2]

end KuramotoCore.QuarterKernel.WeakTangent

end

#print axioms KuramotoCore.QuarterKernel.WeakTangent.tangent_force_row
