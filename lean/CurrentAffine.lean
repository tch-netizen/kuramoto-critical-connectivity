import CurrentAffineRows

noncomputable section
namespace KuramotoCore.Round12.Current
open Real

def charge (A K s : ℝ) := 90/1000+27/100*A+33/100*K+6/100*s

def triangle (A T : ℝ) := A/(778/10000)+T/(946/10000)≤1

variable {A K T s D : ℝ}

theorem triangle_of_face (ha : 0≤A) (ht : 0≤T)
    (hd : 0≤D) (hd' : D≤1/10) (h : A/Y D+T/X D<1) :
    triangle A T := by
  have hp : 0<X D := by unfold X; positivity
  have hq : 0<Y D := by unfold Y; positivity
  exact (add_le_add
    (div_le_div_of_nonneg_left ha hq (show Y D≤778/10000 by unfold Y; linarith only [hd']))
    (div_le_div_of_nonneg_left ht hp (show X D≤946/10000 by unfold X; linarith only [hd']))).trans h.le

set_option maxHeartbeats 800000

theorem Affine.Tested.center {f : Affine} (h : f.Tested) (ha : 0≤A)
    (hk : |K|≤T) (hr : triangle A T) :
    f.atXYZ (A+(T+K)/2) ((T-K)/2) (A-K)≤charge A |K| 0 := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,_⟩ := h
  unfold triangle at hr
  unfold charge atXYZ
  norm_num [Pass,atXYZ] at h₀ h₁ h₂ h₃ h₄
  have w₀ := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr h₀)
  have w₁ := mul_nonneg ha (sub_nonneg.mpr h₁)
  have w₂ := mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr h₂)
  rcases le_total 0 K with hp|hp
  · rw [abs_of_nonneg hp] at w₂ ⊢
    linarith only [w₀,w₁,w₂,mul_nonneg hp (sub_nonneg.mpr h₃),ha,hp]
  · rw [abs_of_nonpos hp] at w₂ ⊢
    linarith only [w₀,w₁,w₂,mul_nonneg (neg_nonneg.mpr hp) (sub_nonneg.mpr h₄),ha,hp]

theorem Affine.Tested.outer {f : Affine} (h : f.Tested) (ha : 0≤A)
    (ht : 0≤T) (hs : 0≤s) (hu : A+T+s≤28/100) (hr : triangle A T) :
    f.atXYZ A T (A+T+s)≤charge A T s := by
  have hlo := h.center ha (show |-T|≤T by rw [abs_neg,abs_of_nonneg ht]) hr
  rw [abs_neg,abs_of_nonneg ht] at hlo
  obtain ⟨_,_,_,_,_,h₅,h₆,h₇⟩ := h
  unfold triangle at hr
  unfold charge atXYZ at hlo ⊢
  norm_num [Pass,atXYZ] at h₅ h₆ h₇
  have hhi : f.a*A+f.b*T+f.c*(28/100)+f.d≤
      90/1000+27/100*A+33/100*T+6/100*(28/100-A-T) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr h₅),
      mul_nonneg ha (sub_nonneg.mpr h₆),mul_nonneg ht (sub_nonneg.mpr h₇),ha,ht]
  rcases le_total f.c (6/100) with hc|hc
  · linarith only [hlo,mul_nonneg hs (sub_nonneg.mpr hc)]
  · linarith only [hhi,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hc)]

theorem Feasible.affine {n : ℕ} {G : Graph n} {R μ x y z L : ℝ} (h : Feasible G R x y z)
    (hn : 0<n) (hd : μ*(n:ℝ)≤(minimumDegree G:ℝ)+1)
    (hm : 6929/10000≤μ) (hm' : μ≤6930/10000) (hp : hard.Valid)
    (hc : ∀f : Affine,f.Tested → f.atXYZ x y z≤L) : gap μ x y z≤L*(1-R) := by
  obtain ⟨θ,j,hl,_,hR,h0,hj,hb⟩ := h
  have he := apply_offer hn G hl hd hR h0 j hj hard hp (L:=L)
    (by rw [hb]; exact fun k u hu=>(asAffine_iff k u μ x y z L).mp (hc _ (tested hu hm hm')))
  rw [hb] at he
  exact he

end KuramotoCore.Round12.Current
end

#print axioms KuramotoCore.Round12.Current.Affine.Tested.center
#print axioms KuramotoCore.Round12.Current.Affine.Tested.outer
#print axioms KuramotoCore.Round12.Current.Feasible.affine
