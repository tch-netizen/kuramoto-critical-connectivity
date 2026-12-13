import PhysicalStrayCost

open scoped BigOperators

namespace KuramotoCore.Round12.WeakStray

open TinyTrial QuarterKernel Projective PhysicalDual

noncomputable def mainRowPairing {n : ℕ} (G : Graph n) (θ : Phase n)
    (B : Finset (Fin n)) (e : Fin n) (v : Phase n) : ℝ :=
  ∑ a∈B,edge G e a*Real.cos (θ e-θ a)*v a

theorem general_zeroExtension_boundary {n : ℕ} (G : Graph n) (θ : Phase n)
    (B : Finset (Fin n)) (v : Phase n) :
    hessianForm G θ (zeroExtension B v)=restrictedQuadratic G θ B v+
      ∑ e∈outside B,mainRowPairing G θ B e (fun a=>(v a)^2) := by
  classical
  rw [hessian_zeroExtension]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  unfold mainRowPairing
  apply Finset.sum_congr rfl
  intro a ha
  have heB : e∉B := by simpa [outside] using he
  have hae : a≠e := by intro h; subst a; exact heB ha
  rw [closedEdge_eq_diag_add,if_neg hae,zero_add,edge_symm G a e,
    show θ a-θ e= -(θ e-θ a) by ring,Real.cos_neg]

theorem general_zeroExtension_laplacian {n : ℕ} (G : Graph n) (θ : Phase n)
    (B : Finset (Fin n)) (v : Phase n) (i : Fin n) (hi : i∈outside B) :
    weightedLaplacian (physicalCosKernel G θ) (zeroExtension B v) i=
      -mainRowPairing G θ B i v := by
  classical
  have hni : i∉B := by simpa [outside] using hi
  unfold weightedLaplacian
  simp only [zeroExtension,if_neg hni,zero_sub,mul_neg,Finset.sum_neg_distrib]
  congr 1
  simp only [mul_ite,mul_zero,Finset.sum_ite_mem,Finset.univ_inter]
  rfl

/-- The signed row elimination also accepts arbitrary main profiles, allowing
the parent certificate's hard-profile corrections to be retained. -/
theorem localMinimum_general_main_stray_cost {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (B : Finset (Fin n)) (hB : (outside B).Nonempty)
    (v : Phase n) :
    0≤restrictedQuadratic G θ B v+
      ∑ e∈outside B,(mainRowPairing G θ B e (fun a=>(v a)^2)-
        (mainRowPairing G θ B e v)^2/(rowField G θ e+((outside B).card : ℝ))) := by
  have hs := localMinimum_stray_schur G h (outside B) hB (zeroExtension B v)
  have he : (∑ i∈outside B,(weightedLaplacian (physicalCosKernel G θ) (zeroExtension B v) i)^2/
      (rowField G θ i+((outside B).card : ℝ)))=
      ∑ i∈outside B,(mainRowPairing G θ B i v)^2/(rowField G θ i+((outside B).card : ℝ)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [general_zeroExtension_laplacian G θ B v i hi,neg_sq]
  rw [he,general_zeroExtension_boundary] at hs
  rw [Finset.sum_sub_distrib]
  linarith only [hs]

theorem mainRowPairing_perturbation {n : ℕ} (G : Graph n) (θ : Phase n)
    (B : Finset (Fin n)) (e : Fin n) (v w : Phase n) :
    |mainRowPairing G θ B e v-mainRowPairing G θ B e w|≤∑ a∈B,|v a-w a| := by
  unfold mainRowPairing
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a∈B,|edge G e a*Real.cos (θ e-θ a)*v a-edge G e a*Real.cos (θ e-θ a)*w a| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro a _ha
      rw [← mul_sub,abs_mul]
      have hh := physicalCosKernel_abs G θ e a
      exact (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans (by rw [one_mul])

end KuramotoCore.Round12.WeakStray

#print axioms KuramotoCore.Round12.WeakStray.localMinimum_general_main_stray_cost
#print axioms KuramotoCore.Round12.WeakStray.mainRowPairing_perturbation
