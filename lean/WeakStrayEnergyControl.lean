import WeakMainSoftBounds
import PhysicalFarStrayCost

open scoped BigOperators

namespace KuramotoCore.Round12.WeakStray

open TinyTrial PhysicalDual

theorem stray_payment_absorption (M n b E P ε U a c Q R : ℝ)
    (_hM : 0≤M) (hn : 0≤n) (hb : 0≤b) (hE : 0≤E) (hP : 0≤P)
    (hε : 0≤ε) (hU : 0≤U) (ha : 0≤a ∧ a≤1) (hc : 0≤c ∧ c≤1)
    (hwidth : U≤ε*n) (hsmall : ε≤M/16)
    (hQ : Q≤E+ε*P+b*U) (hR : R≤E+ε*P+b*U)
    (hpay : M*n*b/4≤a*Q+c*R) : M*n*b≤16*(E+ε*P) := by
  have hbase : 0≤E+ε*P+b*U := by positivity
  have hq := mul_le_mul_of_nonneg_left hQ ha.1
  have hr := mul_le_mul_of_nonneg_left hR hc.1
  have hsum := mul_le_mul_of_nonneg_right (show a+c≤2 by linarith only [ha.2,hc.2]) hbase
  have hw := mul_le_mul_of_nonneg_left hwidth hb
  have he := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hn hb)
  nlinarith only [hpay,hq,hr,hsum,hw,he]

/-- A certified negative far-row cost forces stray mass to be controlled by
the core phase energy. No small stray-to-variance ratio is assumed. -/
theorem localMinimum_stray_energy_control {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (B : Finset (Fin n))
    (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ i∈B,θ i=α+QuarterSupport.angle (j i)+u i+(2*Real.pi)*(m i : ℝ))
    (ε M a c : ℝ) (hε : 0≤ε) (hsmall : ε≤1/2) (hM : 0≤M)
    (habsorb : ε≤M/16) (hu : ∀ i∈B,|u i|≤ε)
    (ha : 0≤a ∧ a≤1) (hc : 0≤c ∧ c≤1)
    (hpay : M*(n : ℝ)*((outside B).card : ℝ)/4≤
      a*restrictedQuadratic G θ B (fun i=>QuarterSupport.quarterCos (j i))+
      c*restrictedQuadratic G θ B (fun i=>QuarterSupport.quarterSin (j i))) :
    M*(n : ℝ)*((outside B).card : ℝ)≤16*(restrictedSameEnergy G B j u+
      ε*(∑ i∈B,∑ k∈B,(u i-u k)^2)) := by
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
  have hwidth : (∑ i∈B,|u i|)≤ε*(n : ℝ) := by
    have hh := Finset.sum_le_sum hu
    simp only [Finset.sum_const,nsmul_eq_mul] at hh
    have hcardN : B.card≤n := by simpa using Finset.card_le_univ B
    have hcard : (B.card : ℝ)≤n := by exact_mod_cast hcardN
    have hm := mul_le_mul_of_nonneg_right hcard hε
    nlinarith only [hh,hm]
  exact stray_payment_absorption M n (outside B).card _ _ ε _ a c _ _ hM
    (Nat.cast_nonneg n) (Nat.cast_nonneg _) hE hP hε hU ha hc hwidth habsorb
    (localMinimum_restricted_soft_upper G h B α j m u hθ ε hε hsmall hu _ (Or.inl rfl))
    (localMinimum_restricted_soft_upper G h B α j m u hθ ε hε hsmall hu _ (Or.inr rfl)) hpay

end KuramotoCore.Round12.WeakStray

#print axioms KuramotoCore.Round12.WeakStray.localMinimum_stray_energy_control
