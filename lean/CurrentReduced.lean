import CurrentShrink

noncomputable section
namespace KuramotoCore.Round12.Current
open Real

variable {n : ℕ} {G : Graph n} {μ D x y z : ℝ}

theorem Region.central (h : Region G μ (1-D) x y z)
    (hn : 0<n) (hd : μ*(n:ℝ)≤(minimumDegree G:ℝ)+1)
    (hm : 6929/10000≤μ) (hm' : μ≤6930/10000) (hp : hard.Valid)
    (hD : 0≤D) (hD' : D≤1/10) {A T K : ℝ}
    (ha : 0≤A) (hk : |K|≤T) (hF : A/Y D+T/X D<1)
    (hx : x=A+(T+K)/2) (hy : y=(T-K)/2) (hz : z=A-K) :
    A/Y₂ D+T/X₂ D<1 := by
  obtain ⟨hf,hx₀,_,hu,hv,hw,_⟩ := h
  have hc := triangle_of_face ha ((abs_nonneg _).trans hk) hD hD' hF
  have hh := hf.affine hn hd hm hm' hp (L:=charge A |K| 0) (by
    intro f he
    rw [hx,hy,hz]
    exact he.center ha hk hc)
  have hg := (floor28 hm hx₀ (abs_le.mp hw).1).trans hh
  apply shrink hD hD' ha (abs_nonneg _) hk
    (by linarith only [hu,hv,hx,hy]) (by linarith only [hu,(abs_le.mp hw).2,hx,hz])
  rw [hx,hy,hz] at hg
  unfold J g
  rw [sq_abs]
  unfold gap at hg
  linarith only [hg]

theorem Region.side (h : Region G μ (1-D) x y z)
    (hn : 0<n) (hd : μ*(n:ℝ)≤(minimumDegree G:ℝ)+1)
    (hm : 6929/10000≤μ) (hm' : μ≤6930/10000) (hp : hard.Valid)
    (hD : 0≤D) (hD' : D≤1/10) (hs : x+y≤z) (hF : x/Y D+y/X D<1) :
    x/Y₂ D+y/X₂ D<1 := by
  obtain ⟨hf,hx,hy,hu,hv,hw,_⟩ := h
  have hc := triangle_of_face hx hy hD hD' hF
  let s := z-(x+y)
  have he : x+y+s=z := by unfold s; ring
  have hh := hf.affine hn hd hm hm' hp (L:=charge x y s) (by
    intro f ht
    have hm₁ := ht.outer hx hy (sub_nonneg.mpr hs)
      (by linarith only [(abs_le.mp hw).2]) hc
    rw [he] at hm₁
    exact hm₁)
  have hg := (floor28 hm hx (abs_le.mp hw).1).trans hh
  apply shrink hD hD' hx hy (le_refl _) (by linarith only [hu,hv])
    (by linarith only [hu,hs,(abs_le.mp hw).2])
  have h₁ : 0≤4*(6929/10000)-2-6*x+6*y-16*D*(6/100) :=
    by linarith only [hu,hy,hD']
  have h₂ := mul_nonneg (sub_nonneg.mpr hs) h₁
  unfold s at hg
  unfold J g charge
  unfold gap charge at hg
  linarith only [hg,h₂,sq_nonneg (z-(x+y))]

def Refined (D x y z : ℝ) :=
  (-(x+y)≤z ∧ |x-y+z|/2/Y₂ D+(x+y-|x-y+z|/2)/X₂ D<1) ∨
  (z≤-(x+y) ∧ y/Y₂ D+x/X₂ D<1)

theorem Region.refined (h : Region G μ (1-D) x y z)
    (hn : 0<n) (hd : μ*(n:ℝ)≤(minimumDegree G:ℝ)+1)
    (hm : 6929/10000≤μ) (hm' : μ≤6930/10000) (hp : hard.Valid)
    (hD : 0≤D) (hD' : D≤1/10) (hr : Polytope D x y z) :
    Refined D x y z := by
  obtain ⟨hx,hy,ho,_,hc⟩ := hr
  rcases hc with ⟨hs,hF⟩|⟨hs,hF⟩
  · refine Or.inl ⟨hs,?_⟩
    rcases le_total 0 (x-y+z) with he|he
    · rw [abs_of_nonneg he] at hF ⊢
      apply h.central hn hd hm hm' hp hD hD' (K:=(x-y-z)/2)
        (by linarith only [he]) _ hF (by ring) (by ring) (by ring)
      exact abs_le.mpr ⟨by linarith only [ho,hy],by linarith only [hy]⟩
    · rw [abs_of_nonpos he] at hF ⊢
      apply h.swap.central hn hd hm hm' hp hD hD' (K:=(y-x+z)/2)
        (by linarith only [he]) _ hF (by ring) (by ring) (by ring)
      exact abs_le.mpr ⟨by linarith only [hs],by linarith only [hx]⟩
  · exact Or.inr ⟨hs,h.swap.side hn hd hm hm' hp hD hD' (by linarith only [hs]) hF⟩

end KuramotoCore.Round12.Current
end

#print axioms KuramotoCore.Round12.Current.Region.refined
