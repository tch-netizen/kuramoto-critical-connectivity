import CurrentQuadratic

noncomputable section
namespace KuramotoCore.Round12.Current

variable {A T K D : ℝ}

theorem J_mono {B U V : ℝ} (hd : D≤1/10)
    (ha : B≤A) (ht : U≤T) (hk : V≤K) (hv : 0≤V) (hl : K-V≤T-U)
    (hs : A+T≤18/100) (hu : 1+3*A+T≤146/100) :
    J D B U V≤J D A T K := by
  have he : 0≤4*(6929/10000)-(1+3*A+T)-(1+3*B+U)+15/100 :=
    by linarith only [ha,ht,hu]
  have hf : 0≤(1-A-T)+(1-B-U)-164/100 := by linarith only [ha,ht,hs]
  have h₁ := mul_nonneg he (show 0≤3*(A-B)+(T-U) by linarith only [ha,ht])
  have h₂ := mul_nonneg hf (show 0≤A-B+(T-U) by linarith only [ha,ht])
  have h₃ := mul_nonneg (sub_nonneg.mpr hk) (show 0≤K+V by linarith only [hk,hv])
  have h₄ := mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr ha)
  have h₅ := mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hk)
  unfold J g charge
  linarith only [h₁,h₂,h₃,h₄,h₅,ha,ht,hl]

theorem shrink (hd : 0≤D) (hd' : D≤1/10) (ha : 0≤A)
    (hk : 0≤K) (ht : K≤T) (hs : A+T≤18/100) (hu : 1+3*A+T≤146/100)
    (hj : J D A T K≤0) :
    A/Y₂ D+T/X₂ D<1 := by
  have hx : 0<X₂ D := by unfold X₂; positivity
  have hy : 0<Y₂ D := by unfold Y₂; positivity
  by_contra! he
  let u := (A/Y₂ D+T/X₂ D)⁻¹
  have h₀ : 0≤u := inv_nonneg.mpr (le_trans zero_le_one he)
  have h₁ : u≤1 := inv_le_one_of_one_le₀ he
  have hp := mul_nonneg h₀ (div_nonneg ha hy.le)
  have hq := mul_nonneg h₀ (div_nonneg (sub_nonneg.mpr ht) hx.le)
  have hr := mul_nonneg h₀ (div_nonneg hk hx.le)
  have hh : u*((T-K)/X₂ D)+u*(K/X₂ D)=u*(T/X₂ D) := by
    rw [←mul_add,←add_div,sub_add_cancel]
  have hh' : u*(A/Y₂ D)+u*((T-K)/X₂ D)+u*(K/X₂ D)=1 := by
    rw [add_assoc,hh,←mul_add]
    exact inv_mul_cancel₀ (ne_of_gt (lt_of_lt_of_le zero_lt_one he))
  have hb := edge_pos hp hq hr hh' hd hd'
  unfold edge at hb
  rw [hh,mul_assoc,mul_assoc,mul_assoc,div_mul_cancel₀ _ hy.ne',
    div_mul_cancel₀ _ hx.ne',div_mul_cancel₀ _ hx.ne'] at hb
  have h₂ : K-u*K≤T-u*T := by
    linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr ht)]
  have hc := J_mono hd' (mul_le_of_le_one_left ha h₁)
    (mul_le_of_le_one_left (hk.trans ht) h₁) (mul_le_of_le_one_left hk h₁)
    (mul_nonneg h₀ hk) h₂ hs hu
  exact (not_lt_of_ge hj) (hb.trans_le hc)

end KuramotoCore.Round12.Current
end

#print axioms KuramotoCore.Round12.Current.shrink
