import CurrentMass

noncomputable section
namespace KuramotoCore.Round12.Current
open Real QuarterSupport Quartic Hull
variable {n : ℕ}

/-- Pointwise projection cost of dropping an offset of at most π/4. -/
theorem offset_bounds_big {t : ℝ} (ht : |t|≤π/4) :
    |1-cos t|≤1/16+3/2*sin (2*t)^2 ∧
    |sin t|≤1/16+3/2*sin (2*t)^2 ∧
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
  have ha : |sin (2*t)|/2≤1/16+1*sin (2*t)^2 := by
    have hs := sq_nonneg (4*|sin (2*t)|-1)
    nlinarith only [hs,sq_abs (sin (2*t))]
  refine ⟨?_,?_,h2⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hu)]
    linarith only [h1,sq_nonneg (sin (2*t))]
  · have hx : |sin (2*t)|/2=|sin t| * cos t := by
      rw [sin_two_mul,abs_mul,abs_mul,abs_of_nonneg hc,abs_of_pos (by norm_num : (0:ℝ)<2)]
      ring
    rw [hx] at ha
    linarith only [ha,h1,mul_le_mul_of_nonneg_right (abs_sin_le_one t) (sub_nonneg.mpr hu)]

theorem label_error_big {x t : ℝ} (k : Fin 4) (m : ℤ)
    (hx : x=angle k+t+2*π*(m:ℝ)) (ht : |t|≤π/4) :
    |quarterCos k-cos x|≤1/16+3/2*sin (2*x)^2 ∧
    |quarterSin k-sin x|≤1/16+3/2*sin (2*x)^2 ∧
    |alt k-cos (2*x)|≤sin (2*x)^2 := by
  obtain ⟨h1,h2,h3⟩ := offset_bounds_big ht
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
  have h4 : |-1+cos t|≤1/16+3/2*sin (2*t)^2 := by
    rwa [show -1+cos t= -(1-cos t) by ring,abs_neg]
  have h5 : |-1+cos (2*t)|≤sin (2*t)^2 := by
    rwa [show -1+cos (2*t)= -(1-cos (2*t)) by ring,abs_neg]
  fin_cases k <;> norm_num [quarterCos,quarterSin,alt,abs_neg] <;> tauto

theorem label_caps_big (hn : 0<n) (θ : Phase n) (j : Fin n → Fin 4)
    (m : Fin n → ℤ) (t : Phase n)
    (hθ : ∀i,θ i=angle (j i)+t i+2*π*(m i:ℝ))
    (ht : ∀i,|t i|≤π/4)
    (h₁ : orderNormSq θ≤2353/1000000*(n:ℝ)^2)
    (h₂ : |av (fun i=>cos (2*θ i))|≤2284/10000)
    (h₄ : 9/10≤av (fun i=>cos (4*θ i))) :
    |mass j 0-mass j 2|≤252/1000 ∧
    |mass j 1-mass j 3|≤252/1000 ∧
    |mass j 0-mass j 1+mass j 2-mass j 3|≤28/100 := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have he (i : Fin n) := label_error_big (j i) (m i) (hθ i) (ht i)
  have hx := avg_err _ _ _ (fun i=>(he i).1)
  have hy := avg_err _ _ _ (fun i=>(he i).2.1)
  have hz := avg_err _ _ _ (fun i=>(he i).2.2)
  obtain ⟨hm₁,hm₂,hm₃⟩ := label_mean j
  have hu := mean_u_sq hn θ rfl
  rw [hm₁,av_add,av_const hn,av_mul,hu] at hx
  rw [hm₂,av_add,av_const hn,av_mul,hu] at hy
  rw [hm₃,hu] at hz
  have hX : |av (fun i=>cos (θ i))|≤4851/100000 := by
    change |cosOrder θ/(n:ℝ)|≤_
    rw [abs_div,abs_of_pos hn',div_le_iff₀ hn']
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    unfold orderNormSq at h₁
    linarith only [h₁,sq_nonneg (sinOrder θ),sq_nonneg (n:ℝ)]
  have hY : |av (fun i=>sin (θ i))|≤4851/100000 := by
    change |sinOrder θ/(n:ℝ)|≤_
    rw [abs_div,abs_of_pos hn',div_le_iff₀ hn']
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    unfold orderNormSq at h₁
    linarith only [h₁,sq_nonneg (cosOrder θ),sq_nonneg (n:ℝ)]
  exact ⟨by linarith only [hx,hX,h₄],by linarith only [hy,hY,h₄],by linarith only [hz,h₂,h₄]⟩

end KuramotoCore.Round12.Current
end

#print axioms KuramotoCore.Round12.Current.label_caps_big
