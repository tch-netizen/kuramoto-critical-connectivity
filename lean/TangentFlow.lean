import TangentCurrent

open scoped BigOperators
noncomputable section
namespace KuramotoCore.QuarterKernel.WeakTangent
open Round12.TinyTrial Round12.Projective

theorem cycle_current_error (f : Fin 4→ℝ) (D : ℝ) (h : ∀p,|f (p+3)-f p|≤D) :
    ∀p, |f p-f 0|≤2*D := by
  have h0 : |f 3-f 0|≤D := h 0
  have h1 : |f 0-f 1|≤D := h 1
  have h2 : |f 1-f 2|≤D := h 2
  intro p
  fin_cases p
  · change |f 0-f 0|≤2*D
    rw [sub_self,abs_zero]
    exact mul_nonneg (by norm_num) ((abs_nonneg _).trans h0)
  · change |f 1-f 0|≤2*D
    rw [abs_sub_comm]
    linarith only [h1,abs_nonneg (f 0-f 1)]
  · change |f 2-f 0|≤2*D
    rw [abs_sub_comm]
    exact (abs_sub_le (f 0) (f 1) (f 2)).trans (by linarith only [h1,h2])
  · change |f 3-f 0|≤2*D
    linarith only [h0,abs_nonneg (f 3-f 0)]

theorem tangent_common_flow {n : ℕ} {M : ℝ} (hM : 0<M) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (B : Finset (Fin n)) (α : ℝ) (j : Fin n→Fin 4)
    (m : Fin n→ℤ) (t : Phase n)
    (hθ : ∀i,θ i=α+QuarterSupport.angle (j i)+t i+(2*Real.pi)*(m i : ℝ))
    (hdeg : ∀i,1+2*d-externalMass M B≤av M B (fun v=>closedEdge G i v))
    (hs : shift (masses M B j)≤1/10^30) :
    let X := masses M B j
    let E := total M B t 2+oppMass M G B j+externalMass M B
    ∃ F : ℝ,∀ p,X p*(1+2*d-X p)/2≤F+6*E ∧ F≤X p*X (p+1)+4*E := by
  let f := fun p=>current M G B j t p (p+1)
  let D0 := 2*oppMass M G B j+2*externalMass M B
  have hstep (p : Fin 4) : |f (p+3)-f p|≤D0 := by
    have hid : p+3+1=p := by fin_cases p <;> decide
    dsimp only [f]
    rw [hid]
    exact current_step hM G h B α j m t hθ hs p
  have H := cycle_current_error f D0 hstep
  have hO := oppMass_nonneg hM G B j
  have hu := external_nonneg hM B
  have hV := square_total_nonneg hM B t
  have hupper (p : Fin 4) :
      contact M G B j p (p+1)≤f 0+2*D0+2*total M B t 2 := by
    have hp : f p-f 0≤2*D0 := (abs_le.mp (H p)).2
    exact (contact_current_error hM G B j t hs p).trans
      (add_le_add (show f p≤f 0+2*D0 by linarith only [hp]) le_rfl)
  refine ⟨f 0,fun p=>⟨?_,?_⟩⟩
  · have hc := contact_degree hM G B j hdeg p
    have ha := hupper p
    have hb := hupper (p+3)
    rw [show p+3+1=p by fin_cases p <;> decide] at hb
    have hh := mul_le_mul_of_nonneg_right (mass_range hs p).2 hu
    dsimp only [D0] at ha hb
    linarith only [hc,ha,hb,hh,hO,hu,hV]
  · have hp := (abs_le.mp (H p)).1
    have hcap : f p≤masses M B j p*masses M B j (p+1) :=
      (current_le_contact hM G B j t p (p+1)).trans (contact_cap hM G B j p (p+1))
    dsimp only [D0] at hp
    linarith only [hp,hcap,hV]

end KuramotoCore.QuarterKernel.WeakTangent
end

#print axioms KuramotoCore.QuarterKernel.WeakTangent.tangent_common_flow
