import TangentFaceForce
import TangentGeometry
import WeakTangentLimits

open scoped BigOperators
noncomputable section

namespace KuramotoCore.QuarterKernel.WeakTangent
open Round12.TinyTrial Round12.Projective

variable {n : ℕ}

def faceDegree (M : ℝ) (G : Graph n) (B : Finset (Fin n)) (j : Fin n→Fin 4)
    (i : Fin n) (f : Fin 4) : ℝ :=
  av M (group B j f) (fun v => closedEdge G i v)

def faceSin (M : ℝ) (G : Graph n) (B : Finset (Fin n)) (j : Fin n→Fin 4)
    (t : Phase n) (i : Fin n) (f : Fin 4) : ℝ :=
  av M (group B j f) (fun v => closedEdge G i v*Real.sin (t i-t v))

def faceCos (M : ℝ) (G : Graph n) (B : Finset (Fin n)) (j : Fin n→Fin 4)
    (t : Phase n) (i : Fin n) (f : Fin 4) : ℝ :=
  av M (group B j f) (fun v => closedEdge G i v*Real.cos (t i-t v))

theorem tangent_sin_error (x : ℝ) : |x-Real.sin x|≤x^2/2 := by
  rcases le_total |x| 3 with h | h
  · rw [abs_sub_comm]
    have he : |x|^3≤3*x^2 := by
      rw [pow_succ,sq_abs,mul_comm]
      exact mul_le_mul_of_nonneg_right h (sq_nonneg x)
    linarith only [he,Round12.abs_sin_sub_identity_le_cube x]
  · have he : |x|+1≤x^2/2 := by
      nlinarith only [h,sq_abs x,sq_nonneg (|x|-3)]
    exact (abs_sub _ _).trans ((add_le_add (le_refl _) (Real.abs_sin_le_one _)).trans he)

theorem tangent_sin_missing (x y r : ℝ) (hr : r≤1) :
    |x-y-r*Real.sin (x-y)|≤(1-r)+(x^2+y^2) := by
  have he := tangent_sin_error (x-y)
  have hb : |(1-r)*Real.sin (x-y)|≤1-r := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hr)]
    exact mul_le_of_le_one_right (sub_nonneg.mpr hr) (Real.abs_sin_le_one _)
  rw [show x-y-r*Real.sin (x-y)=(1-r)*Real.sin (x-y)+(x-y-Real.sin (x-y)) by ring]
  apply (abs_add_le _ _).trans
  exact add_le_add hb (he.trans (by nlinarith only [sq_nonneg (x+y)]))

theorem face_sin_error (M : ℝ) (hM : 0<M) (G : Graph n) (B : Finset (Fin n))
    (j : Fin n→Fin 4) (t : Phase n) (i : Fin n) (f : Fin 4) :
    |masses M B j f*t i-mom M B j t 1 f-faceSin M G B j t i f| ≤
    (masses M B j f-faceDegree M G B j i f) +
      (masses M B j f*(t i)^2+mom M B j t 2 f) := by
  have hh := abs_av_le hM (B:=group B j f)
    (f:=fun v => t i-t v-closedEdge G i v*Real.sin (t i-t v))
    (g:=fun v => (1-closedEdge G i v)+((t i)^2+(t v)^2))
    (fun v _ => tangent_sin_missing _ _ _ (closedEdge_le_one G i v))
  simp only [av_sub,av_add,av_const,mul_one] at hh
  simpa only [masses,mom,pow_one,faceSin,faceDegree] using hh

theorem face_cos_upper (M : ℝ) (hM : 0<M) (G : Graph n) (B : Finset (Fin n))
    (j : Fin n→Fin 4) (t : Phase n) (i : Fin n) (f : Fin 4) :
    faceCos M G B j t i f ≤ masses M B j f := by
  apply le_trans _ (av_le_mass hM G B j f i)
  exact av_mono hM fun v _ =>
    mul_le_of_le_one_right (closedEdge_nonneg G i v) (Real.cos_le_one _)

theorem face_cos_lower (M : ℝ) (hM : 0<M) (G : Graph n) (B : Finset (Fin n))
    (j : Fin n→Fin 4) (t : Phase n) (i : Fin n) (f : Fin 4) :
    faceDegree M G B j i f - faceCos M G B j t i f ≤
    masses M B j f*(t i)^2+mom M B j t 2 f := by
  unfold faceDegree faceCos masses mom
  rw [← av_sub,← av_const,← av_add]
  apply av_mono hM
  intro v _
  rw [show closedEdge G i v-closedEdge G i v*Real.cos (t i-t v)=
    closedEdge G i v*(1-Real.cos (t i-t v)) by ring]
  apply (mul_le_of_le_one_left (sub_nonneg.mpr (Real.cos_le_one _))
    (closedEdge_le_one G i v)).trans
  nlinarith only [Real.one_sub_sq_div_two_le_cos (x:=t i-t v),sq_nonneg (t i+t v)]

theorem face_square_total (M : ℝ) (hM : 0<M) (B : Finset (Fin n))
    (j : Fin n→Fin 4) (t : Phase n) (f : Fin 4) :
    mom M B j t 2 f ≤ total M B t 2 :=
  av_group_le hM B j f _ (fun _ _ => sq_nonneg _)

theorem tangent_face_masses (m : Fin 4→ℝ) (hm : shift m≤1/2)
    (f : Fin 4) (hf : f≠2) : 1/2≤m f ∧ m f≤2 ∧ m f≤1+shift m := by
  have h := delta_bound m f
  simp only [delta,mStar,if_neg hf,abs_le] at h
  exact ⟨by linarith only [hm,h.1],by linarith only [hm,h.2],by linarith only [h.2]⟩

theorem tangent_small_mass (m : Fin 4→ℝ) : m 2≤d+shift m := by
  have h := delta_bound m 2
  simp only [delta,mStar,if_true,abs_le] at h
  unfold d
  linarith only [h.2]

end KuramotoCore.QuarterKernel.WeakTangent

end

#print axioms KuramotoCore.QuarterKernel.WeakTangent.face_sin_error
#print axioms KuramotoCore.QuarterKernel.WeakTangent.face_cos_lower
