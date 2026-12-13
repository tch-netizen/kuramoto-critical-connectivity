import CurrentReflect
import CurrentHardRows

namespace KuramotoCore.Round12.Current
open Real Quartic

variable {n : ℕ} {G : Graph n} {R μ x y z : ℝ}

theorem Feasible.both (h : Feasible G R x y z) (hn : 0<n)
    (hd : μ*(n:ℝ)≤(minimumDegree G:ℝ)+1) (hm : 6929/10000≤μ) (hm' : μ≤6930/10000)
    (hp : hard.Valid) {a b L : ℤ} (hc : Covers hard a b L)
    (hx : 0≤x) (hx' : x≤(a:ℝ)/10000)
    (hy : 0≤y) (hy' : y≤(a:ℝ)/10000) (hz : |z|≤(b:ℝ)/10000) :
    gap μ x y z≤(L:ℝ)/10000*(1-R) ∧ gap μ y x (-z)≤(L:ℝ)/10000*(1-R) :=
  ⟨h.estimate hn hd hm hm' hard hp hc hx hx' hy hy' hz,
    h.swap.estimate hn hd hm hm' hard hp hc hy hy' hx hx' (by rwa [abs_neg])⟩

theorem Feasible.near (h : Feasible G R x y z) (hn : 0<n)
    (hd : μ*(n:ℝ)≤(minimumDegree G:ℝ)+1) (hm : 6929/10000≤μ) (hm' : μ≤6930/10000)
    (hp : hard.Valid) (hr : 995/1000≤R) (hx : 0≤x) (hx' : x≤75/1000)
    (hy : 0≤y) (hy' : y≤75/1000) (hz : |z|≤234/1000) :
    x+y≤52/1000 ∧ gap μ x y z≤97/1000*(1-R) ∧ gap μ y x (-z)≤97/1000*(1-R) := by
  have hD : 1-R≤5/1000 := by linarith only [hr]
  have h₁ := h.both hn hd hm hm' hp hard750 hx (by norm_num; linarith only [hx'])
    hy (by norm_num; linarith only [hy']) (by norm_num; linarith only [hz])
  have h₂ := tighten hm hx hy hx' (abs_le.mp hz).1 hD
    (by push_cast at h₁; linarith only [h₁.1])
  have h₃ := tighten hm hy hx hy' (by linarith only [(abs_le.mp hz).2] : -(234/1000)≤-z)
    hD (by push_cast at h₁; linarith only [h₁.2])
  have h₄ := h.both hn hd hm hm' hp hard550 hx (by norm_num; linarith only [h₂])
    hy (by norm_num; linarith only [h₃]) (by norm_num; linarith only [hz])
  push_cast at h₄
  have ha : gap μ x y z≤97/1000*(1-R) := by linarith only [h₄.1]
  have hb : gap μ y x (-z)≤97/1000*(1-R) := by linarith only [h₄.2]
  exact ⟨sharp_sum hm hx hy h₂ h₃ hz hD ha hb,ha,hb⟩

theorem floor28 (hm : 6929/10000≤μ) (hx : 0≤x) (hz : -(28/100)≤z) :
    gap (6929/10000) x y z≤gap μ x y z := by
  have hp : 0≤1+2*x+z := by linarith only [hx,hz]
  unfold gap
  linarith only [mul_nonneg hp (sub_nonneg.mpr hm)]

theorem tighten252 (hm : 6929/10000≤μ) (hx : 0≤x) (hy : 0≤y)
    (hu : x≤252/1000) (hz : -(28/100)≤z) (hr : 9/10≤R)
    (hg : gap μ x y z≤225/1000*(1-R)) :
    x≤120/1000 := by
  have hf := (floor28 hm hx hz).trans hg
  unfold gap at hf
  by_contra! he
  have hc : 0≤1-2*x+z := by linarith only [hu,hz]
  have hp := mul_nonneg (sub_nonneg.mpr he.le) (sub_nonneg.mpr hu)
  linarith only [hf,hr,he,hp,mul_nonneg hc hy,sq_nonneg (z+(7716/10000-8*x)/2)]

theorem tighten120 (hm : 6929/10000≤μ) (hx : 0≤x) (hy : 0≤y)
    (hu : x≤120/1000) (hz : -(28/100)≤z) (hr : 9/10≤R)
    (hg : gap μ x y z≤140/1000*(1-R)) :
    x≤90/1000 := by
  have hf := (floor28 hm hx hz).trans hg
  unfold gap at hf
  by_contra! he
  have hc : 0≤1-2*x+z := by linarith only [hu,hz]
  have hp := mul_nonneg (sub_nonneg.mpr he.le) (sub_nonneg.mpr hu)
  linarith only [hf,hr,he,hp,mul_nonneg hc hy,sq_nonneg (z+(7716/10000-8*x)/2)]

theorem Feasible.wide (h : Feasible G R x y z) (hn : 0<n)
    (hd : μ*(n:ℝ)≤(minimumDegree G:ℝ)+1) (hm : 6929/10000≤μ) (hm' : μ≤6930/10000)
    (hp : hard.Valid) (hr : 9/10≤R) (hx : 0≤x) (hx' : x≤252/1000)
    (hy : 0≤y) (hy' : y≤252/1000) (hz : |z|≤28/100) :
    x≤90/1000 ∧ y≤90/1000 ∧ gap μ x y z≤122/1000*(1-R) ∧
      gap μ y x (-z)≤122/1000*(1-R) := by
  have hz' : -(28/100)≤-z := by linarith only [(abs_le.mp hz).2]
  have h₁ := h.both hn hd hm hm' hp hard2520 hx (by norm_num; linarith only [hx'])
    hy (by norm_num; linarith only [hy']) (by norm_num; linarith only [hz])
  push_cast at h₁
  have h₂ := tighten252 hm hx hy hx' (abs_le.mp hz).1 hr (by linarith only [h₁.1])
  have h₃ := tighten252 hm hy hx hy' hz' hr (by linarith only [h₁.2])
  have h₄ := h.both hn hd hm hm' hp hard1200 hx (by norm_num; linarith only [h₂])
    hy (by norm_num; linarith only [h₃]) (by norm_num; linarith only [hz])
  push_cast at h₄
  have h₅ := tighten120 hm hx hy h₂ (abs_le.mp hz).1 hr (by linarith only [h₄.1])
  have h₆ := tighten120 hm hy hx h₃ hz' hr (by linarith only [h₄.2])
  have h₇ := h.both hn hd hm hm' hp hard900 hx (by norm_num; linarith only [h₅])
    hy (by norm_num; linarith only [h₆]) (by norm_num; linarith only [hz])
  push_cast at h₇
  exact ⟨h₅,h₆,by linarith only [h₇.1],by linarith only [h₇.2]⟩

end KuramotoCore.Round12.Current

#print axioms KuramotoCore.Round12.Current.Feasible.near
#print axioms KuramotoCore.Round12.Current.Feasible.wide
