import QuarterFiniteHardBudget

open scoped BigOperators

namespace KuramotoCore.QuarterRepair

open Round12.TinyTrial QuarterKernel

theorem supported_variance_eq {n : ℕ} (B : Finset (Fin n)) (v : Phase n)
    (hv : ∀ a,a∉B→v a=0) : variance B v=variance Finset.univ v := by
  apply Finset.sum_subset (Finset.subset_univ B)
  intro a _ha hb
  rw [hv a hb]
  norm_num

theorem centered_clique_energy_lower {n : ℕ} (hn : 0<n) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (v : Phase n) (hv : ∀ a,a∉B→v a=0)
    (hc : ∀ l,(∑ a : retainedQuarterVertices B j l,v a.val)=0)
    (hsize : ∀ l,(n : ℝ)/16≤((group B j l).card : ℝ)) :
    (n : ℝ)*variance Finset.univ v≤16*retainedCliqueEnergy B j v := by
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have hp (l : Fin 4) :
      (n : ℝ)*(∑ a : retainedQuarterVertices B j l,(v a.val)^2)≤
        16*((1/2 : ℝ)*(∑ a : retainedQuarterVertices B j l,
          ∑ b : retainedQuarterVertices B j l,(v a.val-v b.val)^2)) := by
    have hcard : Fintype.card (retainedQuarterVertices B j l)=(group B j l).card :=
      Fintype.card_coe _
    have hpos : 0<Fintype.card (retainedQuarterVertices B j l) := by
      rw [hcard]
      exact_mod_cast (lt_of_lt_of_le (by positivity : (0 : ℝ)<(n : ℝ)/16) (hsize l))
    have he := complete_pair_centered_identity (fun a : retainedQuarterVertices B j l => v a.val) hpos
    have hz : finiteMean (fun a : retainedQuarterVertices B j l => v a.val)=0 := by
      unfold finiteMean
      rw [hc l,zero_div]
    rw [hz,hcard] at he
    simp only [sub_zero] at he
    have hv0 : 0≤∑ a : retainedQuarterVertices B j l,(v a.val)^2 :=
      Finset.sum_nonneg (fun a _ => sq_nonneg (v a.val))
    have hh := mul_le_mul_of_nonneg_right (hsize l) hv0
    nlinarith only [hh,he]
  have hs := Finset.sum_le_sum (fun l (_ : l∈(Finset.univ : Finset (Fin 4))) => hp l)
  simp only [← Finset.mul_sum] at hs
  rw [retained_grouped_sum B j (fun a => (v a)^2)] at hs
  change (n : ℝ)*variance B v≤16*retainedCliqueEnergy B j v at hs
  rw [supported_variance_eq B v hv] at hs
  exact hs

noncomputable def physicalCoupling {n : ℕ} (G : Graph n) (θ s v : Phase n) : ℝ :=
  (1/2 : ℝ)*∑ a,∑ b,edge G a b*Real.cos (θ a-θ b)*(s a-s b)*(v a-v b)

theorem hessian_polarization {n : ℕ} (G : Graph n) (θ s v : Phase n) :
    hessianForm G θ (fun a => s a+v a)=
      hessianForm G θ s+2*physicalCoupling G θ s v+hessianForm G θ v := by
  classical
  have he (w : Phase n) : hessianForm G θ w=
      (1/2 : ℝ)*(∑ a,∑ b,edge G a b*Real.cos (θ a-θ b)*(w a-w b)^2) := by
    rw [hessian_eq_half_ordered_sum]
    simp only [edge,ite_mul,one_mul,zero_mul]
  rw [he,he,he]
  have hp (a b : Fin n) :
      edge G a b*Real.cos (θ a-θ b)*(s a+v a-(s b+v b))^2=
      edge G a b*Real.cos (θ a-θ b)*(s a-s b)^2+
        2*(edge G a b*Real.cos (θ a-θ b)*(s a-s b)*(v a-v b))+
        edge G a b*Real.cos (θ a-θ b)*(v a-v b)^2 := by ring
  simp_rw [hp]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum]
  unfold physicalCoupling
  ring

/-- Finite joint stability, with the actual cross term kept exactly.
The energy lower bound and group-size floor are explicit local-interface inputs. -/
theorem physical_finite_joint_budget {n : ℕ} (hn : 0<n) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (ε : ℝ) (hε : 0<ε) (hsmall : ε≤1/50) (hu : ∀ a,|u a|≤ε)
    (hsize : ∀ l,(n : ℝ)/16≤((group (oppositeGoodSet G j ε) j l).card : ℝ))
    (henergy : (n : ℝ)*variance Finset.univ u≤
      2048*retainedCliqueEnergy (oppositeGoodSet G j ε) j u)
    (v : Phase n) (hv : ∀ a,a∉oppositeGoodSet G j ε→v a=0)
    (hc : ∀ l,(∑ a : retainedQuarterVertices (oppositeGoodSet G j ε) j l,v a.val)=0) :
    0≤(1+28672*ε)*retainedCliqueEnergy (oppositeGoodSet G j ε) j u+
      2*physicalCoupling G θ (fun a => QuarterSupport.quarterCos (j a)) v+
      (1+128*ε)*retainedCliqueEnergy (oppositeGoodSet G j ε) j v ∧
    0≤(1+28672*ε)*retainedCliqueEnergy (oppositeGoodSet G j ε) j u+
      2*physicalCoupling G θ (fun a => QuarterSupport.quarterSin (j a)) v+
      (1+128*ε)*retainedCliqueEnergy (oppositeGoodSet G j ε) j v := by
  have hs := physical_clique_soft_budget hn G h α j m u hθ ε hε hsmall hu
  have hh := physical_hard_budget hn G h α j m u hθ ε hε hsmall hu v hv
  have ht := centered_clique_energy_lower hn (oppositeGoodSet G j ε) j v hv hc hsize
  have hem := mul_le_mul_of_nonneg_left henergy hε.le
  have htm := mul_le_mul_of_nonneg_left ht hε.le
  have hpc := localMinimum_hessian_nonneg G h (fun a => QuarterSupport.quarterCos (j a)+v a)
  have hps := localMinimum_hessian_nonneg G h (fun a => QuarterSupport.quarterSin (j a)+v a)
  rw [hessian_polarization] at hpc hps
  constructor <;> nlinarith only [hs.1,hs.2,hh,hem,htm,hpc,hps]

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.physical_finite_joint_budget
