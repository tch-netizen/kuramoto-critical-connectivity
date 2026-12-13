import TangentFaceRow

open scoped BigOperators
noncomputable section

namespace KuramotoCore.QuarterKernel.WeakTangent
open Round12.TinyTrial Round12.Projective

variable {n : ℕ}

private theorem pair_face_linear (f : Fin 4) (x g b E : ℝ)
    (hx : |x|≤b) (hg : -E≤faceDir f*g) (hE : 0≤E) :
    (x-b*faceDir f)*g ≤ 2*b*E := by
  have h₁ := (faceDir_mul_le f x).trans hx
  have h₂ := (faceDir_mul_le f (-x)).trans ((abs_neg _).le.trans hx)
  have h₃ := mul_le_mul_of_nonpos_left hg (sub_nonpos.mpr h₁)
  calc
    _ = (faceDir f*x-b)*(faceDir f*g) := by
      linear_combination -(x*g) * faceDir_sq f
    _ ≤ _ := h₃.trans (by nlinarith only [mul_le_mul_of_nonneg_right h₂ hE])

private theorem complete_face_pair (M : ℝ) (B : Finset (Fin n))
    (j : Fin n→Fin 4) (t : Phase n) (f : Fin 4) (z : ℝ) :
    av M (group B j f) (fun i => (t i-z)*(masses M B j f*t i-mom M B j t 1 f)) =
    masses M B j f*mom M B j t 2 f-(mom M B j t 1 f)^2 := by
  let r := masses M B j f
  let s := mom M B j t 1 f
  have h₁ : av M (group B j f) t = s := by simp only [s,mom,pow_one]
  have h₂ : av M (group B j f) (fun i => (t i)^2) = mom M B j t 2 f := rfl
  have h₃ : av M (group B j f) (fun _ => z*s)=r*(z*s) := av_const M _ _
  calc
    _ = av M (group B j f) (fun i => r*(t i)^2-(s+z*r)*t i+z*s) := by
      apply av_congr
      intro i _
      unfold r s
      ring
    _ = _ := by
      rw [av_add,av_sub,mul_av,mul_av,h₁,h₂,h₃]
      unfold r s
      ring

theorem tangent_single_face_bound (M : ℝ) (hM : 0<M) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (B : Finset (Fin n)) (α : ℝ) (j : Fin n→Fin 4)
    (m : Fin n→ℤ) (t : Phase n)
    (hθ : ∀i,θ i=α+QuarterSupport.angle (j i)+t i+(2*Real.pi)*(m i : ℝ))
    (hdeg : ∀i,1+2*d-externalMass M B ≤ av M B (fun v=>closedEdge G i v))
    (hshift : shift (masses M B j)≤1/2)
    (b : ℝ) (hb : 0≤b) (ht : ∀i∈B, |t i|≤b)
    (f : Fin 4) (hf : f=1 ∨ f=3) :
    mom M B j t 2 f ≤ 2*(mom M B j t 1 f)^2 +
      32*b*(shift (masses M B j)+externalMass M B+total M B t 2+oppMass M G B j) := by
  have hf' : f≠2 := by rcases hf with rfl | rfl <;> decide
  have hE (i : Fin n) : 0≤faceError M G B j t i := by
    have h₁ := oppRow_nonneg hM G B j i
    have h₂ := shift_nonneg (masses M B j)
    have h₃ := external_nonneg hM B
    have h₄ := square_total_nonneg hM B t
    unfold faceError
    positivity
  have he : masses M B j f*mom M B j t 2 f-(mom M B j t 1 f)^2 ≤
      2*b*av M (group B j f) (faceError M G B j t) := by
    rw [← complete_face_pair M B j t f (b*faceDir f),← mul_av]
    apply av_mono hM
    intro i hi
    obtain ⟨hi₀,hi₁⟩ := Finset.mem_filter.mp hi
    exact pair_face_linear f _ _ b _ (ht i hi₀)
      (tangent_face_row M hM G h B α j m t hθ hdeg hshift f hf i hi₁) (hE i)
  have hs := mul_le_mul_of_nonneg_left (faceError_av M hM G B j t hshift f hf')
    (by positivity : 0≤2*b)
  have hu := mul_le_mul_of_nonneg_right (tangent_face_masses (masses M B j) hshift f hf').1
    (square_mom_nonneg hM B j t f)
  linarith only [he,hs,hu]

/-- Both faces are controlled by their means and the degree, exterior,
variance and opposite-incidence errors. No upper bound on b is required. -/
theorem tangent_face_bound (M : ℝ) (hM : 0<M) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (B : Finset (Fin n)) (α : ℝ) (j : Fin n→Fin 4)
    (m : Fin n→ℤ) (t : Phase n)
    (hθ : ∀i,θ i=α+QuarterSupport.angle (j i)+t i+(2*Real.pi)*(m i : ℝ))
    (hdeg : ∀i,1+2*d-externalMass M B ≤ av M B (fun v=>closedEdge G i v))
    (hshift : shift (masses M B j)≤1/2)
    (b : ℝ) (hb : 0≤b) (ht : ∀i∈B, |t i|≤b) :
    mom M B j t 2 1 + mom M B j t 2 3 ≤ 2*(∑l,(mom M B j t 1 l)^2) +
      64*b*(shift (masses M B j)+externalMass M B+total M B t 2+oppMass M G B j) := by
  have he := tangent_single_face_bound M hM G h B α j m t hθ hdeg hshift b hb ht
  rw [Fin.sum_univ_four]
  linarith only [he 1 (Or.inl rfl),he 3 (Or.inr rfl),
    sq_nonneg (mom M B j t 1 0),sq_nonneg (mom M B j t 1 2)]

end KuramotoCore.QuarterKernel.WeakTangent

end

#print axioms KuramotoCore.QuarterKernel.WeakTangent.tangent_single_face_bound
#print axioms KuramotoCore.QuarterKernel.WeakTangent.tangent_face_bound
