import CurrentReduction

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Current

/-- Homogeneous form of the current gap after taking the rational endpoint
and the largest deficit for this branch. -/
private def cone (p u v w : ℝ) :=
  4*(6929/10000)*p*(p+u)-(p+u)^2-2*(p-v)^2+2*w^2-(16*97*5/1000000)*p^2

private theorem cone_lt {p u v w : ℝ}
    (hu : 0≤u) (hu' : u≤35/100) (hv : 0≤v) (hv' : v≤52/1000)
    (hc : cone 1 u v w≤0) (hf : 0<cone p u v w) : p<1 := by
  by_contra! hp
  have he : 0≤23616/100000*p-u^2-2*v^2+2*w^2 := by
    linarith only [hp, sq_nonneg w,
      mul_nonneg (sub_nonneg.mpr hu') (show 0≤35/100+u by linarith only [hu]),
      mul_nonneg (sub_nonneg.mpr hv') (show 0≤52/1000+v by linarith only [hv])]
  have hn := mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hp) hc
  unfold cone at hn hf
  linarith only [hf,hn,mul_nonneg (sub_nonneg.mpr hp) he]

private theorem center {A T : ℝ} (ha : 0≤A) (ht : 0≤T) (hs : A+T≤52/1000)
    (hg : cone 1 (3*A+T) (A+T) 0≤0) :
    A/(403/10000)+T/(513/10000)<1 := by
  rcases (add_nonneg ha ht).eq_or_lt with he|he
  · linarith only [he,ha,ht]
  apply cone_lt (by positivity) (by linarith only [hs,ht]) (add_nonneg ha ht) hs hg
  unfold cone
  linarith only [sq_pos_of_pos he,sq_nonneg A,sq_nonneg T,mul_nonneg ha ht]

private theorem alternate {x y s : ℝ} (hx : 0≤x) (hy : 0≤y) (hs : 0≤s)
    (hv : x+y≤52/1000) (hu : 3*y+x+s≤35/100)
    (hg : cone 1 (3*y+x+s) (x+y) (2*x+s)≤0) :
    (x+y)/(49/1000)+s/(255/1000)<1 := by
  rcases (add_nonneg (add_nonneg hx hy) hs).eq_or_lt with he|he
  · linarith only [he,hx,hy,hs]
  apply cone_lt (by positivity) hu (add_nonneg hx hy) hv hg
  unfold cone
  linarith only [sq_pos_of_pos he,sq_nonneg x,sq_nonneg y,sq_nonneg s,
    sq_nonneg (y/(49/1000)-s/(255/1000)),mul_nonneg hx hy,mul_nonneg hx hs]

def enclosures (x y z : ℝ) :=
  (z≤-(x+y) ∧ (x+y)/(49/1000)+(-z-(x+y))/(255/1000)<1) ∨
  (-(x+y)≤z ∧ |x-y+z|/2/(403/10000)+(x+y-|x-y+z|/2)/(513/10000)<1)

theorem enclosures_of_small {n : ℕ} {G : Graph n} {D x y z : ℝ}
    (h : Residual G D x y z) (hd : D≤5/1000) : enclosures x y z := by
  obtain ⟨_,_,hr,hx,hy,ho,hz,_⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,hn⟩ := hr
  obtain ⟨hv,hA,hB⟩ := hn (by linarith only [hd])
  obtain ⟨hz₁,hz₂⟩ := abs_le.mp hz
  unfold Z at hz₁ hz₂
  have hm : (6929/10000:ℝ)≤S7Explicit.mu0 := by linarith only [S7Explicit.mu0_bounds.1]
  have ha := (gap_floor hm hx (by linarith only [hd,hz₁])).trans hA
  have hb := (gap_floor hm hy (by linarith only [hd,hz₂] : -(234/1000)≤-z)).trans hB
  unfold gap at ha hb
  rcases le_total z (-(x+y)) with hs|hs
  · refine Or.inl ⟨hs,alternate hx hy (by linarith only [hs]) hv ?_ ?_⟩
    · linarith only [hd,hz₁,hv,hx]
    · unfold cone
      linarith only [hb,hd]
  refine Or.inr ⟨hs,?_⟩
  rcases le_total 0 (x-y+z) with ht|ht
  · rw [abs_of_nonneg ht]
    apply center (by linarith only [ht]) (by linarith only [ho,hy]) (by linarith only [hv])
    unfold cone
    linarith only [ha,hd,sq_nonneg (x-y-z)]
  · rw [abs_of_nonpos ht]
    apply center (by linarith only [ht]) (by linarith only [hs,hx]) (by linarith only [hv])
    unfold cone
    linarith only [hb,hd,sq_nonneg (x-y-z)]

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.enclosures_of_small
