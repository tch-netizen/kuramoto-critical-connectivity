import WeakTangentDerivative

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.WeakTangent

theorem linear_flow (m : Fin 4→ℝ) (J E : ℝ) (i f : Fin 4)
    (hi : i≠2) (hf : f≠2)
    (hl : m i*(1+2*d-m i)/2≤J+6*E) (hu : J≤m 2*m f+4*E) :
    (d-1/2)*delta m i≤delta m 2+d*delta m f+10*E+3/2*(shift m)^2 := by
  have hv (j : Fin 4) : (delta m j)^2≤(shift m)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (delta_bound m j) 2
  have h1 := hv i
  have h2 := hv 2
  have h3 := hv f
  have h4 := sq_nonneg (delta m 2-delta m f)
  have hs : delta m 2=m 2-d := rfl
  have hdi : delta m i=m i-1 := by simp only [delta,mStar,if_neg hi]
  have hdf : delta m f=m f-1 := by simp only [delta,mStar,if_neg hf]
  rw [hdi] at h1
  rw [hs] at h2
  rw [hdf] at h3
  rw [hs,hdf] at h4
  rw [hs,hdi,hdf]
  linarith only [h1,h2,h3,h4,hl,hu]

theorem cone_pair (x t p q E z : ℝ) (hs : x+p+t+q=0) (hE : 0≤E) (hz : 0≤z)
    (hx : (d-1/2)*x≤t+d*q+10*E+3/2*z)
    (hp : (d-1/2)*p≤t+d*q+10*E+3/2*z) :
    (3*d-1)*x+d*(p-q)≤(2-d)*t+50*(E+z) ∧
    x+(4*d-1)*(p-q)≤3*t+50*(E+z) := by
  have he := congrArg (fun r : ℝ=>d*r) hs
  dsimp only at he
  constructor <;> linarith only [hx,hp,hs,he,hE,hz]

theorem flow_cone (m : Fin 4→ℝ) (J E : ℝ) (hE : 0≤E) (hs : (∑i,m i)=3+d)
    (hflow : ∀i,m i*(1+2*d-m i)/2≤J+6*E ∧ J≤m i*m (i+1)+4*E) :
    (3*d-1)*delta m 0+d* |delta m 1-delta m 3|≤
      (2-d)*delta m 2+50*(E+(shift m)^2) ∧
    delta m 0+(4*d-1)* |delta m 1-delta m 3|≤
      3*delta m 2+50*(E+(shift m)^2) := by
  have hsum := delta_sum m hs
  rcases le_total (delta m 3) (delta m 1) with hh|hh
  · rw [abs_of_nonneg (sub_nonneg.mpr hh)]
    have hu : J≤m 2*m 3+4*E := (hflow 2).2
    exact cone_pair _ _ _ _ E _ hsum hE (sq_nonneg _)
      (linear_flow m J E 0 3 (by decide) (by decide) (hflow 0).1 hu)
      (linear_flow m J E 1 3 (by decide) (by decide) (hflow 1).1 hu)
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hh)]
    have hu : J≤m 2*m 1+4*E := by rw [mul_comm]; exact (hflow 1).2
    have hs' : delta m 0+delta m 3+delta m 2+delta m 1=0 := by linarith only [hsum]
    exact cone_pair _ _ _ _ E _ hs' hE (sq_nonneg _)
      (linear_flow m J E 0 1 (by decide) (by decide) (hflow 0).1 hu)
      (linear_flow m J E 3 1 (by decide) (by decide) (hflow 3).1 hu)

end KuramotoCore.QuarterKernel.WeakTangent

#print axioms KuramotoCore.QuarterKernel.WeakTangent.flow_cone
