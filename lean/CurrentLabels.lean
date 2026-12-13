import QuarterOffsets
import HullMeans

noncomputable section
namespace KuramotoCore.Round12.Current
open Real QuarterSupport Quartic

/-- Pointwise projection cost of dropping an offset of at most π/4. -/
theorem offset_bounds {t : ℝ} (ht : |t|≤π/4) :
    |1-cos t|≤1/80+11/2*sin (2*t)^2 ∧
    |sin t|≤1/80+11/2*sin (2*t)^2 ∧
    |1-cos (2*t)|≤sin (2*t)^2 := by
  have hi := abs_le.mp ht
  have hc : 0≤cos t := cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos,hi.1],by linarith [Real.pi_pos,hi.2]⟩
  have he : 0≤cos (2*t) := cos_nonneg_of_mem_Icc
    ⟨by linarith [hi.1],by linarith [hi.2]⟩
  have hu := cos_le_one t
  have hv := cos_le_one (2*t)
  have h2 : |1-cos (2*t)|≤sin (2*t)^2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hv)]
    linarith only [sin_sq_add_cos_sq (2*t),mul_nonneg he (sub_nonneg.mpr hv)]
  have h1 : 1-cos t≤sin (2*t)^2/2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hv),cos_two_mul] at h2
    linarith only [h2,mul_nonneg hc (sub_nonneg.mpr hu)]
  have ha : |sin (2*t)|/2≤1/80+5*sin (2*t)^2 := by
    have hs := sq_nonneg (20*|sin (2*t)|-1)
    nlinarith only [hs,sq_abs (sin (2*t))]
  refine ⟨?_,?_,h2⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hu)]
    linarith only [h1,sq_nonneg (sin (2*t))]
  · have hx : |sin (2*t)|/2=|sin t| * cos t := by
      rw [sin_two_mul,abs_mul,abs_mul,abs_of_nonneg hc,abs_of_pos (by norm_num : (0:ℝ)<2)]
      ring
    rw [hx] at ha
    linarith only [ha,h1,mul_le_mul_of_nonneg_right (abs_sin_le_one t) (sub_nonneg.mpr hu)]

def alt (k : Fin 4) : ℝ := ![1,-1,1,-1] k

theorem label_error {x t : ℝ} (k : Fin 4) (m : ℤ)
    (hx : x=angle k+t+2*π*(m:ℝ)) (ht : |t|≤π/4) :
    |quarterCos k-cos x|≤1/80+11/2*sin (2*x)^2 ∧
    |quarterSin k-sin x|≤1/80+11/2*sin (2*x)^2 ∧
    |alt k-cos (2*x)|≤sin (2*x)^2 := by
  obtain ⟨h1,h2,h3⟩ := offset_bounds ht
  have hp : x=angle k+t+(m:ℝ)*(2*π) := by rw [hx]; ring
  have hc : cos x=quarterCos k*cos t-quarterSin k*sin t := by
    rw [hp,cos_add_int_mul_two_pi,cos_add,(angle_trig _).1,(angle_trig _).2]
  have hs : sin x=quarterSin k*cos t+quarterCos k*sin t := by
    rw [hp,sin_add_int_mul_two_pi,sin_add,(angle_trig _).1,(angle_trig _).2]
  have hq : cos (2*x)=alt k*cos (2*t) := by
    rw [cos_two_mul,cos_two_mul,hc]
    fin_cases k <;> norm_num [alt,quarterCos,quarterSin] <;>
      linarith only [sin_sq_add_cos_sq t]
  have hu : sin (2*x)^2=sin (2*t)^2 := by
    have hw : alt k^2=1 := by fin_cases k <;> norm_num [alt]
    have h := sin_sq_add_cos_sq (2*x)
    rw [hq,mul_pow,hw] at h
    linarith only [h,sin_sq_add_cos_sq (2*t)]
  rw [hu,hq,hc,hs]
  have h4 : |-1+cos t|≤1/80+11/2*sin (2*t)^2 := by
    rwa [show -1+cos t= -(1-cos t) by ring,abs_neg]
  have h5 : |-1+cos (2*t)|≤sin (2*t)^2 := by
    rwa [show -1+cos (2*t)= -(1-cos (2*t)) by ring,abs_neg]
  fin_cases k <;> norm_num [quarterCos,quarterSin,alt,abs_neg] <;> tauto

end KuramotoCore.Round12.Current
end

#print axioms KuramotoCore.Round12.Current.label_error
