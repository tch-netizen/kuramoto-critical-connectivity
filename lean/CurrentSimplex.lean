import CurrentAlignment

noncomputable section
namespace KuramotoCore.Round12.Current

def X (D : ℝ) : ℝ := 4942/100000+451/1000*D
def Y (D : ℝ) : ℝ := 3881/100000+389/1000*D
def Z (D : ℝ) : ℝ := 2284/10000+D/2

/-- A lower bound for sixteen times the current gap of the larger box. -/
def g (A T s : ℝ) :=
  4*(6929/10000)*(1+3*A+T+s)-(1+3*A+T+s)^2-2*(1-A-T)^2+2*s^2

variable {A T s D : ℝ}

theorem g_X (hd : 0≤D) (hd' : D≤1/10) :
    16*(122/1000)*D<g 0 (X D) 0 := by
  unfold g X
  linarith only [hd,mul_nonneg hd (sub_nonneg.mpr hd')]

theorem g_Y (hd : 0≤D) (hd' : D≤1/10) :
    16*(122/1000)*D<g (Y D) 0 0 := by
  unfold g Y
  linarith only [hd,mul_nonneg hd (sub_nonneg.mpr hd')]

theorem g_mono {B U : ℝ} (ha : B≤A) (ht : U≤T)
    (hs : A+T≤18/100) (hu : 1+3*A+T+s≤146/100) :
    g B U s≤g A T s := by
  have he : 0≤4*(6929/10000)-(1+3*A+T+s)-(1+3*B+U+s)+15/100 :=
    by linarith only [ha,ht,hu]
  have hf : 0≤(1-A-T)+(1-B-U)-164/100 := by linarith only [ha,ht,hs]
  have h₁ := mul_nonneg he (show 0≤3*(A-B)+(T-U) by linarith only [ha,ht])
  have h₂ := mul_nonneg hf (show 0≤A-B+(T-U) by linarith only [ha,ht])
  unfold g
  linarith only [h₁,h₂,ha,ht]

theorem g_face (hd : 0≤D) (hd' : D≤1/10) (hs : 0≤s)
    {p q : ℝ} (hp : 0≤p) (hq : 0≤q) (he : p+q=1) :
    16*(122/1000)*D<g (p*Y D) (q*X D) s := by
  have hv : 3*Y D≤1/4 := by unfold Y; linarith only [hd']
  have hw : X D≤1/4 := by unfold X; linarith only [hd']
  have hl : 0≤4*(6929/10000)-2*(1+3*(p*Y D)+q*X D) := by
    linarith only [mul_le_mul_of_nonneg_left hv hp,mul_le_mul_of_nonneg_left hw hq,he]
  have h₁ : g (p*Y D) (q*X D) 0≤g (p*Y D) (q*X D) s := by
    unfold g
    linarith only [mul_nonneg hl hs,sq_nonneg s]
  have h₂ : p*g (Y D) 0 0+q*g 0 (X D) 0≤g (p*Y D) (q*X D) 0 := by
    have h₃ := mul_nonneg (mul_nonneg hp hq) (sq_nonneg (3*Y D-X D))
    have h₄ := mul_nonneg (mul_nonneg hp hq) (sq_nonneg (Y D-X D))
    have eq : q=1-p := by linarith only [he]
    rw [eq] at h₃ h₄ ⊢
    unfold g
    linarith only [h₃,h₄]
  apply lt_of_lt_of_le _ (h₂.trans h₁)
  have hx := g_X hd hd'
  have hy := g_Y hd hd'
  have hm := min_le_left (g (Y D) 0 0) (g 0 (X D) 0)
  have hn := min_le_right (g (Y D) 0 0) (g 0 (X D) 0)
  apply lt_of_lt_of_le (lt_min hy hx)
  simpa only [←add_mul,he,one_mul] using
    add_le_add (mul_le_mul_of_nonneg_left hm hp) (mul_le_mul_of_nonneg_left hn hq)

theorem simplex (hd : 0≤D) (hd' : D≤1/10) (hs : 0≤s)
    (ha : 0≤A) (ht : 0≤T) (hv : A+T≤18/100) (hu : 1+3*A+T+s≤146/100)
    (hg : g A T s≤16*(122/1000)*D) :
    A/Y D+T/X D<1 := by
  have hx : 0<X D := by unfold X; positivity
  have hy : 0<Y D := by unfold Y; positivity
  by_contra! he
  let r := A/Y D+T/X D
  have hr : 0<r := lt_of_lt_of_le zero_lt_one he
  have hp := div_nonneg ha hy.le
  have hq := div_nonneg ht hx.le
  have hf := g_face hd hd' hs (div_nonneg hp hr.le) (div_nonneg hq hr.le)
    (by rw [←add_div]; exact div_self hr.ne')
  have h₁ : A/Y D/r*Y D≤A := by
    rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hy.ne']
    exact div_le_self ha he
  have h₂ : T/X D/r*X D≤T := by
    rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hx.ne']
    exact div_le_self ht he
  exact (not_lt_of_ge hg) (hf.trans_le (g_mono h₁ h₂ hv hu))

end KuramotoCore.Round12.Current
end

#print axioms KuramotoCore.Round12.Current.simplex
