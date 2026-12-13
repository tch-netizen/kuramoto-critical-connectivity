import CurrentAffine

noncomputable section
namespace KuramotoCore.Round12.Current

def X₂ (D : ℝ) := 4942/100000+350/1000*D
def Y₂ (D : ℝ) := 3881/100000+355/1000*D

def J (D A T K : ℝ) := g A T 0+8*K^2-16*D*charge A K 0

def edge (p q r D : ℝ) := J D (p*Y₂ D) ((q+r)*X₂ D) (r*X₂ D)

variable {p q r D : ℝ}

theorem edge_zero (hp : 0≤p) (hq : 0≤q) (hr : 0≤r) (he : p+q+r=1) :
    0<edge p q r 0 := by
  have h := g_face (le_refl 0) (by norm_num) (le_refl 0) hp (add_nonneg hq hr)
    (by linarith only [he])
  unfold edge J X₂ Y₂
  unfold X Y at h
  linarith only [h,sq_nonneg (r*(4942/100000+350/1000*0))]

set_option maxHeartbeats 1200000

/-- Subtract one square so every remaining quadratic coefficient is positive. -/
theorem edge_tenth (hp : 0≤p) (hq : 0≤q) (hr : 0≤r) (he : p+q+r=1) :
    0<edge p q r (1/10) := by
  have h₀ : 0<(p+q+r)^2 := by rw [he]; norm_num
  have h₁ := mul_nonneg hq hr
  have h₂ := mul_nonneg hp hr
  have h₃ := sq_nonneg (r-285/1000*p-62/100*q)
  have h₄ := sq_nonneg r
  have h₅ : r=1-p-q := by linarith only [he]
  rw [h₅] at h₀ h₁ h₂ h₃ h₄ ⊢
  unfold edge J X₂ Y₂ g charge
  linarith only [h₀,h₁,h₂,h₃,h₄,sq_nonneg p,sq_nonneg q,mul_nonneg hp hq]

theorem edge_pos (hp : 0≤p) (hq : 0≤q) (hr : 0≤r) (he : p+q+r=1)
    (hd : 0≤D) (hd' : D≤1/10) : 0<edge p q r D := by
  have h₀ := edge_zero hp hq hr he
  have h₁ := edge_tenth hp hq hr he
  have hf : 0<(1-10*D)*edge p q r 0+10*D*edge p q r (1/10) := by
    rcases hd.eq_or_lt with h|h
    · rw [←h]; simpa using h₀
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith only [hd']) h₀.le)
      (mul_pos (by positivity) h₁)
  have hu := mul_nonneg hd (sub_nonneg.mpr hd')
  have h₂ := mul_nonneg hu (sq_nonneg (3*p*(355/1000)+(q+r)*(350/1000)))
  have h₃ := mul_nonneg hu (sq_nonneg (p*(355/1000)+(q+r)*(350/1000)))
  have h₄ := mul_nonneg hu (mul_nonneg hr (show 0≤16*(33/100)-8*(350/1000)*r by
    linarith only [he,hp,hq]))
  unfold edge J X₂ Y₂ g charge at hf ⊢
  linarith only [hf,h₂,h₃,h₄,mul_nonneg hu hp]

end KuramotoCore.Round12.Current
end

#print axioms KuramotoCore.Round12.Current.edge_pos
