import WeakTangentDefs

namespace KuramotoCore.QuarterKernel.WeakTangent

/-- Collection of the higher-order losses, with no division by a defect. -/
theorem endpoint_loss (b h u V O L W : ℝ)
    (h_b : 0≤b) (h_h : 0≤h) (h_u : 0≤u) (h_V : 0≤V) (h_L : 0≤L)
    (hOL : O≤L) (hW : W≤100*(V^2+b^2*L))
    (hV : V≤20000*(L+b*h+b*u)) :
    10^7*((h*b+h^2)*V+V^2+W+u*V+O*V+b^2*O) ≤
      3*10^13*((b+h)*h*V+(V+b^2)*L+u*V) + 3*10^13*b*u*V := by
  have he := mul_le_mul_of_nonneg_right hV h_V
  have ho := mul_le_mul_of_nonneg_right hOL h_V
  have hb := mul_le_mul_of_nonneg_left hOL (sq_nonneg b)
  linarith only [he,ho,hb,hW,mul_nonneg h_V h_L,mul_nonneg (sq_nonneg b) h_L,
    mul_nonneg h_u h_V,mul_nonneg (mul_nonneg h_b h_h) h_V,
    mul_nonneg (sq_nonneg h) h_V,mul_nonneg (mul_nonneg h_b h_u) h_V]

theorem endpoint_loss_small (b h u V L s η : ℝ)
    (h_b : 0≤b) (h_h : 0≤h) (h_u : 0≤u) (h_V : 0≤V) (h_L : 0≤L)
    (hs : 0<s) (hs1 : s≤1) (he : 0<η)
    (hb : b≤1/10^30) (hh : h≤1/10^30)
    (hVb : V≤4*b^2) (hVs : V≤4*b*η*s^3/10^7) :
    3*10^13*((b+h)*h*V+(V+b^2)*L+u*V) + 3*10^13*b*u*V ≤
      1/1000*h*V+1/100*L+η*s^2*u/1000 := by
  have hhV := mul_le_mul_of_nonneg_right (add_le_add hb hh) (mul_nonneg h_h h_V)
  have hb2 := pow_le_pow_left₀ h_b hb 2
  have hVL := mul_le_mul_of_nonneg_right (add_le_add hVb (le_refl (b^2))) h_L
  have hbL := mul_le_mul_of_nonneg_right hb2 h_L
  have hs3 : s^3 ≤ s^2 := by linarith only [mul_le_mul_of_nonneg_left hs1 (sq_nonneg s)]
  have ht := mul_le_mul hb hs3 (pow_nonneg hs.le 3) (by norm_num)
  have hη := mul_le_mul_of_nonneg_right ht he.le
  have hsmall : V ≤ (1/10^36)*η*s^2 := by
    linarith only [hη,hVs,mul_nonneg he.le (sq_nonneg s)]
  have huV := mul_le_mul_of_nonneg_left hsmall h_u
  have hbu := mul_le_mul_of_nonneg_right hb (mul_nonneg h_u h_V)
  linarith only [hhV,hVL,hbL,huV,hbu,mul_nonneg h_h h_V,h_L,
    mul_nonneg (mul_nonneg he.le (sq_nonneg s)) h_u]

/-- Closing the endpoint estimate includes the cases where any loss vanishes. -/
theorem endpoint_absorption (b h u V O L W s η : ℝ)
    (h_b : 0≤b) (h_h : 0≤h) (h_u : 0≤u) (h_V : 0≤V)
    (_h_O : 0≤O) (h_L : 0≤L) (_h_W : 0≤W)
    (hs : 0<s) (hs1 : s≤1) (heta : η=1/800000)
    (hb : b≤1/10^30) (hh : h≤1/10^30) (hOL : O≤L)
    (hVb : V≤4*b^2) (hVs : V≤4*b*η*s^3/10^7)
    (hW : W≤100*(V^2+b^2*L)) (hV : V≤20000*(L+b*h+b*u))
    (hraw : η*s^2*u/500 ≤ -5/1000*h*V-5/100*L +
      10^7*((h*b+h^2)*V+V^2+W+u*V+O*V+b^2*O)) :
    u=0 ∧ V=0 := by
  have he : 0<η := by linarith only [heta]
  have ht := (endpoint_loss b h u V O L W h_b h_h h_u h_V h_L hOL hW hV).trans
    (endpoint_loss_small b h u V L s η h_b h_h h_u h_V h_L hs hs1 he hb hh hVb hVs)
  have hp := mul_nonneg h_h h_V
  have hq := mul_nonneg (mul_nonneg he.le (sq_nonneg s)) h_u
  have hzero : η*s^2*u=0 := by linarith only [hraw,ht,hp,hq,h_L]
  have hu := (mul_eq_zero.mp hzero).resolve_left (show η*s^2 ≠ 0 by positivity)
  have hl : L=0 := by linarith only [hraw,ht,hp,hq,h_L]
  have hv : h*V=0 := by linarith only [hraw,ht,hp,hq,h_L]
  have he2 := mul_le_mul_of_nonneg_right hV h_V
  rw [hu,hl] at he2
  exact ⟨hu,by nlinarith only [he2,congrArg (fun t => b*t) hv,sq_nonneg V]⟩

end KuramotoCore.QuarterKernel.WeakTangent

#print axioms KuramotoCore.QuarterKernel.WeakTangent.endpoint_loss
#print axioms KuramotoCore.QuarterKernel.WeakTangent.endpoint_loss_small
#print axioms KuramotoCore.QuarterKernel.WeakTangent.endpoint_absorption
