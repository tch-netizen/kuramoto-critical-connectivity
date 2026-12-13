import NearMuZeroProfile

open scoped BigOperators

namespace KuramotoCore.QuarterRepair

open Round12.TinyTrial

noncomputable def finiteMean {A : Type} [Fintype A] (u : A → ℝ) : ℝ :=
  (∑ a,u a)/(Fintype.card A : ℝ)

theorem finite_mean_sum_zero {A : Type} [Fintype A] (u : A → ℝ)
    (hA : 0<Fintype.card A) : (∑ a,(u a-finiteMean u))=0 := by
  unfold finiteMean
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hne : (Fintype.card A : ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hA
  field_simp

theorem complete_pair_centered_identity {A : Type} [Fintype A] (u : A → ℝ)
    (hA : 0<Fintype.card A) :
    (1/2 : ℝ)*(∑ a,∑ b,(u a-u b)^2)=
      (Fintype.card A : ℝ)*(∑ a,(u a-finiteMean u)^2) := by
  let v := fun a => u a-finiteMean u
  have hv : (∑ a,v a)=0 := finite_mean_sum_zero u hA
  have hp (a b : A) : (u a-u b)^2=(v a)^2+(v b)^2-2*v a*v b := by dsimp [v]; ring
  simp_rw [hp]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.sum_mul,hv,mul_zero,sub_zero]
  change (1/2 : ℝ)*((Fintype.card A : ℝ)*(∑ a,(v a)^2)+
    (Fintype.card A : ℝ)*(∑ a,(v a)^2))=(Fintype.card A : ℝ)*(∑ a,(v a)^2)
  ring

theorem weighted_centered_le_uniform_variance {A : Type} [Fintype A]
    (ρ u : A → ℝ) (F M K : ℝ) (hF : 0<F)
    (hs : (∑ a,ρ a)=F) (hM : (∑ a,ρ a*u a)=M) (hρ : ∀ a,ρ a≤K) :
    (∑ a,ρ a*(u a-M/F)^2)≤K*(∑ a,(u a-finiteMean u)^2) := by
  have he := weighted_shift_decomposition ρ u F M (finiteMean u) hF hs hM
  have hnon := div_nonneg (sq_nonneg (M-F*finiteMean u)) hF.le
  have hm : (∑ a,ρ a*(u a-finiteMean u)^2)≤K*(∑ a,(u a-finiteMean u)^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_right (hρ a) (sq_nonneg _))
  linarith only [he,hnon,hm]

noncomputable def retainedCliqueEnergy {n : ℕ} (B : Finset (Fin n))
    (j : Fin n → Fin 4) (u : Phase n) : ℝ :=
  (1/2 : ℝ)*∑ l,∑ a : retainedQuarterVertices B j l,∑ b : retainedQuarterVertices B j l,
    (u a.val-u b.val)^2

/-- Completing only the within-quarter hard form to cliques gives a positive
normalizing energy. This comparison does not alter graph stationarity. -/
theorem repaired_profile_le_clique {n : ℕ} (hn : 0<n) (B : Finset (Fin n)) (j : Fin n → Fin 4)
    (u : Phase n)
    (V : (l : Fin 4) → retainedQuarterVertices B j l → retainedQuarterVertices B j (l+1) → ℝ)
    (F : ℝ) (hF : 0<F)
    (hs : ∀ l,(∑ a,repairedDegree B j V l a)=F)
    (hdegree : ∀ l a,repairedDegree B j V l a≤n)
    (hsize : ∀ l,(n : ℝ)/16≤((group B j l).card : ℝ)) :
    repairedProfileEnergy B j u V F≤16*retainedCliqueEnergy B j u := by
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have hbound (l : Fin 4) :
      (∑ a,repairedDegree B j V l a*(u a.val-repairedWeightedMean B j u V l/F)^2)≤
      16*((1/2 : ℝ)*∑ a : retainedQuarterVertices B j l,∑ b : retainedQuarterVertices B j l,
        (u a.val-u b.val)^2) := by
    let w := fun a : retainedQuarterVertices B j l => u a.val
    have hm : (∑ a,repairedDegree B j V l a*w a)=repairedWeightedMean B j u V l := by
      unfold repairedWeightedMean repairedDegree
      apply Finset.sum_congr rfl
      intro a _ha
      ring
    have hh := weighted_centered_le_uniform_variance (repairedDegree B j V l) w F
      (repairedWeightedMean B j u V l) (n : ℝ) hF (hs l) hm (hdegree l)
    have hcard : Fintype.card (retainedQuarterVertices B j l)=(group B j l).card := Fintype.card_coe _
    have hApos : (0 : ℝ)<(group B j l).card := lt_of_lt_of_le (by positivity) (hsize l)
    have hA : 0<Fintype.card (retainedQuarterVertices B j l) := by
      rw [hcard]
      exact_mod_cast hApos
    have he := complete_pair_centered_identity w hA
    rw [hcard] at he
    have hv0 : 0≤∑ a,(w a-finiteMean w)^2 := Finset.sum_nonneg (fun a _ => sq_nonneg _)
    have hp := mul_le_mul_of_nonneg_right (hsize l) hv0
    change (∑ a,repairedDegree B j V l a*(w a-repairedWeightedMean B j u V l/F)^2)≤_
    nlinarith only [hh,he,hp]
  have hsums := Finset.sum_le_sum (fun l (_ : l∈(Finset.univ : Finset (Fin 4))) => hbound l)
  unfold repairedProfileEnergy retainedCliqueEnergy
  simp only [← Finset.mul_sum] at hsums
  nlinarith only [hsums]

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.repaired_profile_le_clique
