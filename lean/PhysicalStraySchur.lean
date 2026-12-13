import FiniteStraySchur
import WeakStrayBridge

open scoped BigOperators

namespace KuramotoCore.Round12.WeakStray

open TinyTrial QuarterKernel PhysicalDual

noncomputable def physicalCosKernel {n : ℕ} (G : Graph n) (θ : Phase n)
    (i j : Fin n) : ℝ := edge G i j*Real.cos (θ i-θ j)

theorem physicalCosKernel_symm {n : ℕ} (G : Graph n) (θ : Phase n) (i j : Fin n) :
    physicalCosKernel G θ j i=physicalCosKernel G θ i j := by
  unfold physicalCosKernel
  rw [edge_symm G j i,show θ j-θ i= -(θ i-θ j) by ring,Real.cos_neg]

theorem physicalCosKernel_abs {n : ℕ} (G : Graph n) (θ : Phase n) (i j : Fin n) :
    |physicalCosKernel G θ i j|≤1 := by
  unfold physicalCosKernel
  rw [abs_mul,abs_of_nonneg (edge_nonneg G i j)]
  simpa only [one_mul] using mul_le_mul (edge_le_one G i j) (Real.abs_cos_le_one _)
    (abs_nonneg _) (by norm_num : (0 : ℝ)≤1)

theorem physicalCosKernel_dirichlet {n : ℕ} (G : Graph n) (θ v : Phase n) :
    weightedDirichlet (physicalCosKernel G θ) v=hessianForm G θ v := by
  classical
  rw [hessian_eq_half_ordered_sum]
  simp only [weightedDirichlet,physicalCosKernel,edge,ite_mul,one_mul,zero_mul]

theorem localMinimum_rowField_nonneg {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (i : Fin n) : 0≤rowField G θ i := by
  classical
  simpa only [rowField,edge,ite_mul,one_mul,zero_mul] using
    (localMinimum_vertex_conditions G h i).2

/-- A genuine finite-graph Schur bound on an arbitrary set of exceptional
vertices. The stray count regularizes every denominator, including zero fields. -/
theorem localMinimum_stray_schur {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (S : Finset (Fin n)) (hS : S.Nonempty) (v : Phase n) :
    (∑ i∈S,(weightedLaplacian (physicalCosKernel G θ) v i)^2/
      (rowField G θ i+(S.card : ℝ)))≤hessianForm G θ v := by
  have hh := finite_stray_schur (physicalCosKernel G θ)
    (physicalCosKernel_symm G θ) (physicalCosKernel_abs G θ)
    (fun w=>by rw [physicalCosKernel_dirichlet]; exact localMinimum_hessian_nonneg G h w)
    S hS (fun i _=>localMinimum_rowField_nonneg G h i) v
  simpa only [physicalCosKernel_dirichlet,physicalCosKernel,rowField] using hh

theorem zeroExtension_outside_laplacian {n : ℕ} (G : Graph n) (θ : Phase n)
    (B : Finset (Fin n)) (j : Fin n → Fin 4) (f : Fin 4 → ℝ)
    (i : Fin n) (hi : i∈outside B) :
    weightedLaplacian (physicalCosKernel G θ) (zeroExtension B (fun a=>f (j a))) i=
      -mainCoupling G θ B j i f := by
  classical
  have hni : i∉B := by simpa [outside] using hi
  unfold weightedLaplacian
  simp only [zeroExtension,if_neg hni,zero_sub,mul_neg,Finset.sum_neg_distrib]
  congr 1
  simp only [mul_ite,mul_zero,Finset.sum_ite_mem,Finset.univ_inter]
  rfl

theorem localMinimum_quarter_stray_schur {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (B : Finset (Fin n)) (hB : (outside B).Nonempty)
    (j : Fin n → Fin 4) (f : Fin 4 → ℝ) :
    (∑ i∈outside B,(mainCoupling G θ B j i f)^2/
      (rowField G θ i+((outside B).card : ℝ)))≤
      hessianForm G θ (zeroExtension B (fun a=>f (j a))) := by
  have hh := localMinimum_stray_schur G h (outside B) hB (zeroExtension B (fun a=>f (j a)))
  convert hh using 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [zeroExtension_outside_laplacian G θ B j f i hi,neg_sq]

end KuramotoCore.Round12.WeakStray

#print axioms KuramotoCore.Round12.WeakStray.localMinimum_stray_schur
#print axioms KuramotoCore.Round12.WeakStray.localMinimum_quarter_stray_schur
