import WeakStrayEnergyControl

open scoped BigOperators

namespace KuramotoCore.Round12.WeakStray

open TinyTrial PhysicalDual

theorem stray_payment_mean_absorption (M n b E P ε U a c Q R : ℝ)
    (hb : 0≤b) (hE : 0≤E) (hP : 0≤P) (hε : 0≤ε) (hU : 0≤U)
    (ha : 0≤a ∧ a≤1) (hc : 0≤c ∧ c≤1)
    (hmean : U≤M*n/16) (hQ : Q≤E+ε*P+b*U) (hR : R≤E+ε*P+b*U)
    (hpay : M*n*b/4≤a*Q+c*R) : M*n*b≤16*(E+ε*P) := by
  have hbase : 0≤E+ε*P+b*U := by positivity
  have hq := mul_le_mul_of_nonneg_left hQ ha.1
  have hr := mul_le_mul_of_nonneg_left hR hc.1
  have hsum := mul_le_mul_of_nonneg_right (show a+c≤2 by linarith only [ha.2,hc.2]) hbase
  have hw := mul_le_mul_of_nonneg_left hmean hb
  nlinarith only [hpay,hq,hr,hsum,hw]

theorem restricted_pair_energy_bound {n : ℕ} (B : Finset (Fin n)) (u : Phase n) :
    (∑ i∈B,∑ k∈B,(u i-u k)^2)≤2*(n : ℝ)*variance B u := by
  have hid : (∑ i∈B,∑ k∈B,(u i-u k)^2)=
      2*(B.card : ℝ)*(∑ i∈B,(u i)^2)-2*(∑ i∈B,u i)^2 := by
    simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,← Finset.sum_mul]
    ring
  have hcard : (B.card : ℝ)≤n := by
    exact_mod_cast (show B.card≤n by simpa using Finset.card_le_univ B)
  have hV : 0≤∑ i∈B,(u i)^2 := Finset.sum_nonneg (fun i _=>sq_nonneg _)
  have hm := mul_le_mul_of_nonneg_right hcard hV
  unfold variance
  nlinarith only [hid,hm,sq_nonneg (∑ i∈B,u i)]

theorem restricted_same_le_half_pair {n : ℕ} (G : Graph n)
    (B : Finset (Fin n)) (j : Fin n → Fin 4) (u : Phase n) :
    restrictedSameEnergy G B j u≤(1/2:ℝ)*(∑ i∈B,∑ k∈B,(u i-u k)^2) := by
  unfold restrictedSameEnergy
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro i _hi
  apply Finset.sum_le_sum
  intro k _hk
  split_ifs
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (Projective.closedEdge_le_one G i k) (sq_nonneg (u i-u k))
  · exact sq_nonneg _

/-- A tiny mean offset, rather than a tiny maximum cutoff relative to the far
margin, absorbs the boundary term and controls every distant vertex by core variance. -/
theorem localMinimum_stray_variance_control {n : ℕ} (hn : 0<n) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (B : Finset (Fin n))
    (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ i∈B,θ i=α+QuarterSupport.angle (j i)+u i+(2*Real.pi)*(m i : ℝ))
    (ε M a c : ℝ) (hε : 0≤ε) (hsmall : ε≤1/2) (hu : ∀ i∈B,|u i|≤ε)
    (ha : 0≤a ∧ a≤1) (hc : 0≤c ∧ c≤1)
    (hmean : (∑ i∈B,|u i|)≤M*(n : ℝ)/16)
    (hpay : M*(n : ℝ)*((outside B).card : ℝ)/4≤
      a*restrictedQuadratic G θ B (fun i=>QuarterSupport.quarterCos (j i))+
      c*restrictedQuadratic G θ B (fun i=>QuarterSupport.quarterSin (j i))) :
    M*((outside B).card : ℝ)≤32*variance B u := by
  have hE : 0≤restrictedSameEnergy G B j u := by
    unfold restrictedSameEnergy
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg
    intro i _hi
    apply Finset.sum_nonneg
    intro k _hk
    split_ifs
    · exact mul_nonneg (Projective.closedEdge_nonneg G i k) (sq_nonneg _)
    · exact le_rfl
  have hP : 0≤∑ i∈B,∑ k∈B,(u i-u k)^2 :=
    Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun k _=>sq_nonneg _))
  have hU : 0≤∑ i∈B,|u i| := Finset.sum_nonneg (fun i _=>abs_nonneg _)
  have hraw := stray_payment_mean_absorption M n (outside B).card _ _ ε _ a c _ _
    (Nat.cast_nonneg _) hE hP hε hU ha hc hmean
    (localMinimum_restricted_soft_upper G h B α j m u hθ ε hε hsmall hu _ (Or.inl rfl))
    (localMinimum_restricted_soft_upper G h B α j m u hθ ε hε hsmall hu _ (Or.inr rfl)) hpay
  have he := restricted_same_le_half_pair G B j u
  have hp := restricted_pair_energy_bound B u
  have hεP := mul_le_mul_of_nonneg_right hsmall hP
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have hh : (n : ℝ)*(M*((outside B).card : ℝ))≤(n : ℝ)*(32*variance B u) := by
    nlinarith only [hraw,he,hp,hεP]
  exact (mul_le_mul_left hnR).mp hh

end KuramotoCore.Round12.WeakStray

#print axioms KuramotoCore.Round12.WeakStray.localMinimum_stray_variance_control
