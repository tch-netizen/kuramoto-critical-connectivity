import FarGlobalKernel

noncomputable section

namespace KuramotoCore.Round12.FarGlobal.Data

theorem clip_interpolate (p : Data) (c D : ℝ) (h : -1≤D) (h' : D≤1) :
    2*p.clip c D ≤ (1+D)*p.clip c 1 + (1-D)*p.clip c (-1) := by
  have h₁ : 0≤1+D := by linarith
  have h₂ := sub_nonneg.mpr h'
  have h₃ := mul_le_mul_of_nonneg_left (le_max_left (p.K c 1) 0) h₁
  have h₄ := mul_le_mul_of_nonneg_left (le_max_left (p.K c (-1)) 0) h₂
  unfold clip
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  refine max_le ?_ ?_
  · rw [show 2*p.K c D = (1+D)*p.K c 1 + (1-D)*p.K c (-1) by unfold K; ring]
    exact add_le_add h₃ h₄
  · rw [mul_zero]
    exact add_nonneg (mul_nonneg h₁ (le_max_right _ _))
      (mul_nonneg h₂ (le_max_right _ _))

theorem M_swap (p : Data) {c s : ℝ} (h : c^2+s^2=1) :
    p.M s 1 = p.M c (-1) := by
  have he : 2*s^2-1= -(2*c^2-1) := by linarith only [h]
  dsimp only [M]
  rw [he,neg_sq]
  ring

theorem orbit_endpoint_signed (p : Data) (hp : p.Valid) (hm : p.Masks)
    {c s : ℝ} (hc : c^2+s^2=1) :
    p.orbit c s 1 ≤ p.M c 1 := by
  have H := p.orbit_endpoint hp hm (abs_nonneg c) (abs_nonneg s)
    (by simpa only [sq_abs] using hc)
  have he : p.M |c| 1=p.M c 1 := by unfold M; rw [sq_abs]
  rw [he] at H
  have hswap (x d : ℝ) : p.clip |x| d + p.clip (-|x|) d = p.clip x d + p.clip (-x) d := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx,neg_neg,add_comm]
  unfold orbit at H ⊢
  linarith only [H,hswap c 1,hswap s (-1)]

/-- Pointwise majorization of the four relative rotations, before any averaging. -/
theorem orbit_le (p : Data) (hp : p.Valid) (hm : p.Masks)
    {c s D : ℝ} (hc : c^2+s^2=1) (h : -1≤D) (h' : D≤1) :
    p.orbit c s D ≤ p.M c D := by
  have H₁ := p.orbit_endpoint_signed hp hm hc
  have H₂ := p.orbit_endpoint_signed hp hm (show s^2+c^2=1 by linarith)
  rw [p.M_swap hc] at H₂
  have ha := mul_le_mul_of_nonneg_left H₁ (by linarith : 0≤1+D)
  have hb := mul_le_mul_of_nonneg_left H₂ (by linarith : 0≤1-D)
  have he : 2*p.M c D = (1+D)*p.M c 1 + (1-D)*p.M c (-1) := by unfold M; ring
  have hD : -1≤-D := by linarith
  have hD' : -D≤1 := by linarith
  unfold orbit at ha hb ⊢
  linarith only [ha,hb,he,p.clip_interpolate c D h h',p.clip_interpolate (-c) D h h',
    p.clip_interpolate s (-D) hD hD',p.clip_interpolate (-s) (-D) hD hD']

end KuramotoCore.Round12.FarGlobal.Data

end

#print axioms KuramotoCore.Round12.FarGlobal.Data.orbit_le
