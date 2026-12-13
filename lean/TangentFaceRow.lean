import TangentFaceErrors

open scoped BigOperators
noncomputable section

namespace KuramotoCore.QuarterKernel.WeakTangent
open Round12.TinyTrial Round12.Projective

variable {n : ℕ}

def faceDir (f : Fin 4) : ℝ := if f=1 then -1 else 1

theorem faceDir_sq (f : Fin 4) : (faceDir f)^2=1 := by
  unfold faceDir; split <;> norm_num

theorem faceDir_mul_le (f : Fin 4) (x : ℝ) : faceDir f*x ≤ |x| := by
  unfold faceDir
  split
  · rw [neg_one_mul]; exact neg_le_abs _
  · rw [one_mul]; exact le_abs_self _

theorem tangent_face_direction (M : ℝ) (hM : 0<M) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (B : Finset (Fin n)) (α : ℝ) (j : Fin n→Fin 4)
    (m : Fin n→ℤ) (t : Phase n)
    (hθ : ∀i,θ i=α+QuarterSupport.angle (j i)+t i+(2*Real.pi)*(m i : ℝ))
    (f : Fin 4) (hf : f=1 ∨ f=3) (i : Fin n) (hi : j i=f) :
    faceCos M G B j t i 0 - faceCos M G B j t i 2 -
      faceDir f*faceSin M G B j t i f ≤ oppRow M G B j i + externalMass M B := by
  have he := tangent_force_row M hM G h B α j m t hθ i
  change |faceSin M G B j t i (j i) - faceCos M G B j t i (j i+1) +
    faceCos M G B j t i (j i+3)| ≤ _ at he
  rw [hi,abs_le] at he
  rcases hf with rfl | rfl
  · rw [show faceDir 1= -1 by norm_num [faceDir]]
    rw [show (1:Fin 4)+1=2 by decide,show (1:Fin 4)+3=0 by decide] at he
    linarith only [he.2]
  · rw [show faceDir 3=1 by unfold faceDir; rw [if_neg (by decide : (3:Fin 4)≠1)]]
    rw [show (3:Fin 4)+1=0 by decide,show (3:Fin 4)+3=2 by decide] at he
    linarith only [he.1]

theorem tangent_face_degree (M : ℝ) (G : Graph n) (B : Finset (Fin n))
    (j : Fin n→Fin 4)
    (hdeg : ∀i,1+2*d-externalMass M B ≤ av M B (fun v=>closedEdge G i v))
    (f : Fin 4) (hf : f=1 ∨ f=3) (i : Fin n) (hi : j i=f) :
    1+2*d-externalMass M B ≤ faceDegree M G B j i 0 + faceDegree M G B j i 2 +
      faceDegree M G B j i f + oppRow M G B j i := by
  have he := hdeg i
  rw [av_four M B j _ 0] at he
  change 1+2*d-externalMass M B ≤ faceDegree M G B j i 0 + faceDegree M G B j i 1 +
    faceDegree M G B j i 2 + faceDegree M G B j i 3 at he
  change _ ≤ _ + faceDegree M G B j i (j i+2)
  rw [hi]
  rcases hf with rfl | rfl
  · rw [show (1:Fin 4)+2=3 by decide]
    linarith only [he]
  · rw [show (3:Fin 4)+2=1 by decide]
    linarith only [he]

def faceError (M : ℝ) (G : Graph n) (B : Finset (Fin n)) (j : Fin n→Fin 4)
    (t : Phase n) (i : Fin n) : ℝ :=
  2*oppRow M G B j i + (3*shift (masses M B j)+2*externalMass M B+2*total M B t 2)
    + 4*(t i)^2

/-- Completing the internal sine row costs at most one unit per missing entry.
The degree surplus pays this before any integration or loss in the leading term. -/
theorem tangent_face_row (M : ℝ) (hM : 0<M) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (B : Finset (Fin n)) (α : ℝ) (j : Fin n→Fin 4)
    (m : Fin n→ℤ) (t : Phase n)
    (hθ : ∀i,θ i=α+QuarterSupport.angle (j i)+t i+(2*Real.pi)*(m i : ℝ))
    (hdeg : ∀i,1+2*d-externalMass M B ≤ av M B (fun v=>closedEdge G i v))
    (hshift : shift (masses M B j)≤1/2)
    (f : Fin 4) (hf : f=1 ∨ f=3) (i : Fin n) (hi : j i=f) :
    -(faceError M G B j t i) ≤ faceDir f*(masses M B j f*t i-mom M B j t 1 f) := by
  have h₁ := tangent_face_direction M hM G h B α j m t hθ f hf i hi
  have h₂ := tangent_face_degree M G B j hdeg f hf i hi
  have h₃ := face_sin_error M hM G B j t i f
  have h₄ := face_cos_lower M hM G B j t i 0
  have h₅ := face_cos_upper M hM G B j t i 2
  have h₆ : faceDegree M G B j i 2 ≤ masses M B j 2 := av_le_mass hM G B j 2 i
  rw [abs_sub_comm] at h₃
  have h₇ := (faceDir_mul_le f _).trans h₃
  have h₈ := tangent_small_mass (masses M B j)
  have hm₀ := tangent_face_masses (masses M B j) hshift 0 (by decide)
  have hmf := tangent_face_masses (masses M B j) hshift f
    (by rcases hf with rfl | rfl <;> decide)
  unfold faceError
  linarith only [h₁,h₂,h₄,h₅,h₆,h₇,h₈,hmf.2.2,
    mul_le_mul_of_nonneg_right hmf.2.1 (sq_nonneg (t i)),
    mul_le_mul_of_nonneg_right hm₀.2.1 (sq_nonneg (t i)),
    face_square_total M hM B j t 0,face_square_total M hM B j t f]

theorem faceError_av (M : ℝ) (hM : 0<M) (G : Graph n) (B : Finset (Fin n))
    (j : Fin n→Fin 4) (t : Phase n) (hshift : shift (masses M B j)≤1/2)
    (f : Fin 4) (hf : f≠2) :
    av M (group B j f) (faceError M G B j t) ≤
      8*(shift (masses M B j)+externalMass M B+total M B t 2+oppMass M G B j) := by
  have hm := (tangent_face_masses (masses M B j) hshift f hf).2.1
  have hs := shift_nonneg (masses M B j)
  have hu := external_nonneg hM B
  have hv := square_total_nonneg hM B t
  have ho := oppMass_nonneg hM G B j
  have he := mul_le_mul_of_nonneg_right hm
    (by positivity : 0≤3*shift (masses M B j)+2*externalMass M B+2*total M B t 2)
  unfold faceError
  rw [av_add,av_add,mul_av,av_const,mul_av]
  change 2*av M (group B j f) (oppRow M G B j) +
    masses M B j f*(3*shift (masses M B j)+2*externalMass M B+2*total M B t 2) +
    4*mom M B j t 2 f ≤ _
  linarith only [he,oppRow_group hM G B j f,face_square_total M hM B j t f,hs,hu,ho]

end KuramotoCore.QuarterKernel.WeakTangent

end

#print axioms KuramotoCore.QuarterKernel.WeakTangent.tangent_face_row
#print axioms KuramotoCore.QuarterKernel.WeakTangent.faceError_av
