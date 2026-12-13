import SmallArcTrial

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Arc PhysicalDual
variable {n : ℕ} {P : Fin n → Point} {θ : Phase n}

theorem Trial.valid_field (t : Trial) (h : t.Sane) : t.field.Valid := by
  refine ⟨fun U hu=>mul_nonneg (h.2.2.2.2.2 U hu).1 hu.D_nonneg,
    fun U=>Real.sqrt t.wx*(t.f U).1,fun U=>Real.sqrt t.wy*(t.f U).2,?_⟩
  intro U W
  change t.wx*((t.f U).1-(t.f W).1)*((t.f U).1-(t.f W).1)+
    t.wy*((t.f U).2-(t.f W).2)*((t.f U).2-(t.f W).2)=_
  rw [←mul_sub,←mul_sub,mul_pow,mul_pow,Real.sq_sqrt h.1,Real.sq_sqrt h.2.1]
  ring

theorem track_pair (ht : Tracks θ P) (i j : Fin n) :
    Real.cos (θ i-θ j)=cosPair (P i) (P j) ∧
    Real.sin (θ i-θ j)=sinPair (P i) (P j) := by
  rw [Real.cos_sub,Real.sin_sub,(ht i).1,(ht i).2,(ht j).1,(ht j).2]
  exact ⟨cos_pair _ _,sin_pair _ _⟩

def tests (P : Fin n → Point) (f g : Point → ℝ) : Fin 2 → Phase n :=
  ![fun i=>f (P i),fun i=>g (P i)]

theorem raw_kernel (ht : Tracks θ P) (b : Field) (w : Rates)
    {f g : Point → ℝ} (hf : ∀U W,b.dist U W=(f U-f W)^2+(g U-g W)^2)
    (i j : Fin n) :
    kernel θ (fun k=>b.price (P k)+rent w (P k))
      (fun k=>b.force (P k)+torque w (P k)) (tests P f g) i j=
      b.raw (P i) (P j)+extra w (P i) (P j) := by
  unfold kernel
  rw [Fin.sum_univ_two]
  change _+_+_+(Real.cos _*(f (P i)-f (P j))^2+Real.cos _*(g (P i)-g (P j))^2)=_
  unfold Field.raw
  rw [extra_field,hf,(track_pair ht i j).1,(track_pair ht i j).2]
  ring

theorem physical_nonneg (G : Graph n) (hl : IsLocalMinimum G θ)
    (hd : S7Explicit.mu0*(n:ℝ)≤(minimumDegree G:ℝ)+1) (h : Aligned P) (ht : Tracks θ P)
    {b : Field} (hb : b.Valid) {w : Rates} (hw : ∀a e,0≤w a e) :
    0≤pairInt (fun i j=>b.clip w (P i) (P j)) := by
  classical
  obtain ⟨hp,f,g,hf⟩ := hb
  have hm (i : Fin n) : S7Explicit.mu0*(n:ℝ)≤(G.degree i:ℝ)+1 := by
    have hh : minimumDegree G≤G.degree i := G.minDegree_le_degree i
    exact hd.trans (add_le_add_right (by exact_mod_cast hh : (minimumDegree G:ℝ)≤(G.degree i:ℝ)) 1)
  have hp' (i : Fin n) : 0≤b.price (P i)+rent w (P i) :=
    add_nonneg (hp _ (h.valid i)) (rent_nonneg hw _)
  have hu := localMinimum_clipped_kernel G hl (fun k=>b.price (P k)+rent w (P k))
    (fun k=>b.force (P k)+torque w (P k)) (tests P f g) (S7Explicit.mu0*(n:ℝ)) hp' hm
  simp_rw [raw_kernel ht b w hf] at hu
  rw [Finset.sum_add_distrib] at hu
  have hh : 0≤∑i,∑j,b.clip w (P i) (P j) := by
    simp only [Field.clip,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith only [hu]
  simp only [pairInt,integ,Quartic.av,←Finset.mul_sum,←Finset.sum_div]
  have hn := N_pos
  positivity

theorem physical_le (G : Graph n) (hl : IsLocalMinimum G θ)
    (hd : S7Explicit.mu0*(n:ℝ)≤(minimumDegree G:ℝ)+1) (h : Aligned P) (ht : Tracks θ P)
    {b : Field} (hb : b.Valid) {R : Point → Point → ℝ} (hr : paid b R)
    {q : Prices} (hq : q.Valid (boxesOf P)) :
    35/1000*V P^2≤pairInt (fun i j=>b.idealCost (P i) (P j))+
      pairInt (fun i j=>R (P i) (P j))+
      2*(integ (fun i=>(P i).D*q.fee (boxesOf P) (P i))+
        pairInt (fun i j=>q.transfer (P i) (P j))+
        4/100*sumSq (sineM P)+65/10000*V P^2) := by
  have ha : amount (q.total P)≤11*(3382/1000000) :=
    (total_amount h hq).trans (mul_le_mul_of_nonneg_left h.bound (by norm_num))
  have hh := (physical_nonneg G hl hd h ht hb (total_nonneg h hq)).trans
    (pair_le (fun i j=>clip_le hr (total_nonneg h hq) ha (h.valid i) (h.valid j)))
  rw [pair_sub,pair_add,pair_add,avg_extra h,pair_sep,int_mul] at hh
  unfold V
  have hg := flow_total h hq
  unfold V at hg
  linarith only [hh,hg]

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.physical_le
