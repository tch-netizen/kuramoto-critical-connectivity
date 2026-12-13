import CurrentSimplex

noncomputable section
namespace KuramotoCore.Round12.Current
open Real Quartic Hull

variable {n : ℕ} {G : Graph n} {μ R x y z : ℝ}

theorem Region.swap (h : Region G μ R x y z) : Region G μ R y x (-z) := by
  obtain ⟨hf,hx,hy,hx',hy',hz,hA,hB,hC⟩ := h
  refine ⟨hf.swap,hy,hx,hy',hx',by rwa [abs_neg],hB,by rwa [neg_neg],?_⟩
  intro hr
  obtain ⟨hw,hu,hv⟩ := hC hr
  exact ⟨by rwa [add_comm],hv,by rwa [neg_neg]⟩

theorem Feasible.third (h : Feasible G R x y z) (hn : 0<n)
    (hd : (6929/10000:ℝ)*(n:ℝ)≤(minimumDegree G:ℝ)+1) :
    |z|≤Z (1-R) := by
  obtain ⟨θ,j,hl,hns,hR,_,hj,hb⟩ := h
  obtain ⟨_,_,hz₁,hz₂⟩ := Cone.Root.broad_support hn G hd θ hl hns rfl rfl rfl
  have he (i : Fin n) : |alt (j i)-cos (2*θ i)|≤sin (2*θ i)^2 := by
    obtain ⟨t,m,ht,hq⟩ := hj i
    exact (label_error (j i) m ht hq).2.2
  have hu := avg_err _ _ _ he
  have hm := (label_mean j).2.2
  rw [hm,hb,mean_u_sq hn θ hR] at hu
  have heq : boxes x y z 0-boxes x y z 1+boxes x y z 2-boxes x y z 3=z := by
    change (1+2*x+z)/4-(1+2*y-z)/4+(1-2*x+z)/4-(1-2*y-z)/4=z
    ring
  rw [heq] at hu
  exact hu.trans (add_le_add (abs_le.mpr ⟨hz₁,hz₂⟩) le_rfl)

def Face (D x y z : ℝ) :=
  (-(x+y)≤z ∧ |x-y+z|/2/Y D+(x+y-|x-y+z|/2)/X D<1) ∨
  (z≤-(x+y) ∧ y/Y D+x/X D<1)

def Polytope (D x y z : ℝ) := 0≤x ∧ 0≤y ∧ z≤x-y ∧ |z|≤Z D ∧ Face D x y z

theorem Region.face (h : Region G μ R x y z) (hm : 6929/10000≤μ)
    (hr : 9/10≤R) (hr' : R≤1) (ho : z≤x-y) : Face (1-R) x y z := by
  obtain ⟨_,hx,hy,hx',hy',hz,hA,hB,_⟩ := h
  obtain ⟨hz₁,hz₂⟩ := abs_le.mp hz
  have hd := sub_nonneg.mpr hr'
  have hd' : 1-R≤1/10 := by linarith only [hr]
  have hu := (floor28 hm hx hz₁).trans hA
  have hv := (floor28 hm hy (by linarith only [hz₂] : -(28/100)≤-z)).trans hB
  unfold gap at hu hv
  have hc : x+y≤18/100 := by linarith only [hx',hy']
  rcases le_total (-(x+y)) z with hs|hs
  · refine Or.inl ⟨hs,?_⟩
    rcases le_total 0 (x-y+z) with he|he
    · rw [abs_of_nonneg he]
      apply simplex hd hd' (le_refl 0) (by linarith only [he]) (by linarith only [ho,hy])
        (by linarith only [hc]) (by linarith only [hx',hz₂])
      unfold g
      linarith only [hu,sq_nonneg (x-y-z)]
    · rw [abs_of_nonpos he]
      apply simplex hd hd' (le_refl 0) (by linarith only [he]) (by linarith only [hs,hx])
        (by linarith only [hc]) (by linarith only [hy',hz₁])
      unfold g
      linarith only [hv,sq_nonneg (x-y-z)]
  · refine Or.inr ⟨hs,?_⟩
    have hp : 0≤-z-(x+y) := by linarith only [hs]
    apply simplex hd hd' hp hy hx (by linarith only [hc]) (by linarith only [hy',hz₁])
    unfold g
    linarith only [hv,mul_nonneg hx hp,sq_nonneg x]

theorem Region.orient (h : Region G μ R x y z) (hn : 0<n) (hm : 6929/10000≤μ)
    (hd : μ*(n:ℝ)≤(minimumDegree G:ℝ)+1) (hr : 9/10≤R) (hr' : R≤1) :
    ∃u v w,Region G μ R u v w ∧ Polytope (1-R) u v w := by
  have hd' := (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg n)).trans hd
  rcases le_total z (x-y) with he|he
  · exact ⟨x,y,z,h,h.2.1,h.2.2.1,he,h.1.third hn hd',h.face hm hr hr' he⟩
  have hw : -z≤y-x := by linarith only [he]
  exact ⟨y,x,-z,h.swap,h.2.2.1,h.2.1,hw,h.swap.1.third hn hd',h.swap.face hm hr hr' hw⟩

end KuramotoCore.Round12.Current
end

#print axioms KuramotoCore.Round12.Current.Region.orient
