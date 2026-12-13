import PhaseBinEdges
import QuarterHardResponse

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.PhysicalDual

open Projective

def phaseLaplacian {m : ℕ} (C : Fin m → Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun l k=>(if l=k then ∑ j,C l j else 0)-C l k

def quotientWeights {m : ℕ} (W : Fin m → Fin m → ℝ) (φ ε : Fin m → ℝ)
    (l k : Fin m) : ℝ := W l k*(Real.cos (φ l-φ k)+ε l+ε k)

theorem phaseLaplacian_mulVec {m : ℕ} (C : Fin m → Fin m → ℝ) (z : Fin m → ℝ)
    (l : Fin m) : (phaseLaplacian C).mulVec z l=∑ k,C l k*(z l-z k) := by
  simp only [phaseLaplacian,Matrix.mulVec,dotProduct,sub_mul,Finset.sum_sub_distrib,
    ite_mul,zero_mul,mul_sub,Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [Finset.sum_mul]

theorem phaseLaplacian_quadratic {m : ℕ} (C : Fin m → Fin m → ℝ)
    (hC : ∀ l k,C l k=C k l) (z : Fin m → ℝ) :
    dotProduct (star z) ((phaseLaplacian C).mulVec z)=
      (1/2 : ℝ)*∑ l,∑ k,C l k*(z l-z k)^2 := by
  have hh := QuarterKernel.weightedDirichlet_eq_laplacian C (fun l k=>hC k l) z
  simpa only [dotProduct,Pi.star_apply,star_trivial,phaseLaplacian_mulVec,
    QuarterKernel.weightedDirichlet,QuarterKernel.weightedLaplacian] using hh.symm

theorem phaseLaplacian_psd_of_quadratic {m : ℕ} (C : Fin m → Fin m → ℝ)
    (hC : ∀ l k,C l k=C k l)
    (hQ : ∀ z : Fin m → ℝ,0≤∑ l,∑ k,C l k*(z l-z k)^2) :
    (phaseLaplacian C).PosSemidef := by
  constructor
  · ext l k
    simp only [Matrix.conjTranspose_apply,star_trivial,phaseLaplacian]
    by_cases he : l=k
    · subst k
      rfl
    · simp only [he,Ne.symm he,if_false,zero_sub]
      rw [hC]
  · intro z
    rw [phaseLaplacian_quadratic C hC z]
    exact mul_nonneg (by norm_num) (hQ z)

theorem localMinimum_closed_row_force {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (i : Fin n) :
    (∑ j,closedEdge G i j*Real.sin (θ i-θ j))=0 := by
  classical
  have hf : (∑ j,TinyTrial.edge G i j*Real.sin (θ i-θ j))=0 := by
    simpa only [TinyTrial.edge,ite_mul,one_mul,zero_mul] using
      (localMinimum_vertex_conditions G h i).1
  simp_rw [closedEdge_eq_diag_add,add_mul,Finset.sum_add_distrib]
  simp [hf]

theorem binEdgeMass_force_residual {n m : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (label : Fin n → Fin m) (φ ε : Fin m → ℝ)
    (hS : ∀ i j,|Real.sin (θ i-θ j)-Real.sin (φ (label i)-φ (label j))|≤
      ε (label i)+ε (label j)) (l : Fin m) :
    |∑ k,binEdgeMass G label l k*Real.sin (φ l-φ k)|≤
      ∑ k,binEdgeMass G label l k*(ε l+ε k) := by
  have hf : (∑ i∈phaseBin label l,∑ j,closedEdge G i j*Real.sin (θ i-θ j))=0 := by
    apply Finset.sum_eq_zero
    intro i _hi
    exact localMinimum_closed_row_force G h i
  have he : (∑ i∈phaseBin label l,∑ j,closedEdge G i j*Real.sin (φ l-φ (label j)))=
      ∑ i∈phaseBin label l,∑ j,closedEdge G i j*
        (Real.sin (φ l-φ (label j))-Real.sin (θ i-θ j)) := by
    simp only [mul_sub,Finset.sum_sub_distrib,hf,sub_zero]
  have hbound : |∑ i∈phaseBin label l,∑ j,closedEdge G i j*Real.sin (φ l-φ (label j))|≤
      ∑ i∈phaseBin label l,∑ j,closedEdge G i j*(ε l+ε (label j)) := by
    rw [he]
    calc
      _ ≤ ∑ i∈phaseBin label l,|∑ j,closedEdge G i j*
        (Real.sin (φ l-φ (label j))-Real.sin (θ i-θ j))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i∈phaseBin label l,∑ j,|closedEdge G i j*
        (Real.sin (φ l-φ (label j))-Real.sin (θ i-θ j))| := by
        apply Finset.sum_le_sum
        intro i _hi
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j _hj
        rw [abs_mul,abs_of_nonneg (closedEdge_nonneg G i j),abs_sub_comm]
        have his : label i=l := (Finset.mem_filter.mp hi).2
        have hh := hS i j
        rw [his] at hh
        exact mul_le_mul_of_nonneg_left hh (closedEdge_nonneg G i j)
  rw [binEdgeMass_row_reweight G label (fun l k=>Real.sin (φ l-φ k)) l,
    binEdgeMass_row_reweight G label (fun l k=>ε l+ε k) l,
    abs_div,abs_of_nonneg (sq_nonneg (n : ℝ))]
  exact div_le_div_of_nonneg_right hbound (sq_nonneg _)

theorem binEdgeMass_quotient_psd {n m : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (label : Fin n → Fin m) (φ ε : Fin m → ℝ)
    (hC : ∀ i j,|Real.cos (θ i-θ j)-Real.cos (φ (label i)-φ (label j))|≤
      ε (label i)+ε (label j)) :
    (phaseLaplacian (quotientWeights (binEdgeMass G label) φ ε)).PosSemidef := by
  have hsym (l k : Fin m) : quotientWeights (binEdgeMass G label) φ ε l k=
      quotientWeights (binEdgeMass G label) φ ε k l := by
    have hc : Real.cos (φ k-φ l)=Real.cos (φ l-φ k) := by rw [← neg_sub,Real.cos_neg]
    unfold quotientWeights
    rw [binEdgeMass_symm G label l k,hc]
    ring
  apply phaseLaplacian_psd_of_quadratic _ hsym
  intro z
  have hactual : 0≤∑ i,∑ j,closedEdge G i j*
      (Real.cos (θ i-θ j)*(z (label i)-z (label j))^2) := by
    rw [closed_trial_sum]
    exact mul_nonneg (by norm_num) (localMinimum_hessian_nonneg G h _)
  have hsum : 0≤∑ i,∑ j,closedEdge G i j*
      ((Real.cos (φ (label i)-φ (label j))+ε (label i)+ε (label j))*
      (z (label i)-z (label j))^2) := by
    apply hactual.trans
    apply Finset.sum_le_sum
    intro i _hi
    apply Finset.sum_le_sum
    intro j _hj
    apply mul_le_mul_of_nonneg_left _ (closedEdge_nonneg G i j)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hh := (abs_le.mp (hC i j)).2
    linarith
  have he : (∑ l,∑ k,quotientWeights (binEdgeMass G label) φ ε l k*(z l-z k)^2)=
      (∑ i,∑ j,closedEdge G i j*
      ((Real.cos (φ (label i)-φ (label j))+ε (label i)+ε (label j))*
      (z (label i)-z (label j))^2))/(n : ℝ)^2 := by
    unfold quotientWeights
    simp_rw [mul_assoc]
    exact binEdgeMass_reweight G label (fun l k=>
      (Real.cos (φ l-φ k)+ε l+ε k)*(z l-z k)^2)
  rw [he]
  exact div_nonneg hsum (sq_nonneg _)

/-- Necessary finite quotient data for an actual physical local minimum.
Capacities use one common mass vector, and the final condition is full matrix
positive semidefiniteness with an explicit angular-error Laplacian. -/
structure PhaseQuotientFeasible {m : ℕ} (μ : ℝ) (φ ε x : Fin m → ℝ)
    (W : Fin m → Fin m → ℝ) : Prop where
  mass_nonneg : ∀ l,0≤x l
  mass_sum : (∑ l,x l)=1
  edge_symm : ∀ l k,W l k=W k l
  edge_nonneg : ∀ l k,0≤W l k
  capacity : ∀ l k,W l k≤x l*x k
  degree : ∀ l,μ*x l≤∑ k,W l k
  force : ∀ l,|∑ k,W l k*Real.sin (φ l-φ k)|≤∑ k,W l k*(ε l+ε k)
  hessian : (phaseLaplacian (quotientWeights W φ ε)).PosSemidef

theorem localMinimum_phase_quotient {n m : ℕ} (hn : 0<n) (G : Graph n)
    [DecidableRel G.Adj] {θ : Phase n} (h : IsLocalMinimum G θ)
    (label : Fin n → Fin m) (μ : ℝ) (φ ε : Fin m → ℝ)
    (hD : ∀ i,μ*(n : ℝ)≤(G.degree i : ℝ)+1)
    (hS : ∀ i j,|Real.sin (θ i-θ j)-Real.sin (φ (label i)-φ (label j))|≤
      ε (label i)+ε (label j))
    (hC : ∀ i j,|Real.cos (θ i-θ j)-Real.cos (φ (label i)-φ (label j))|≤
      ε (label i)+ε (label j)) :
    PhaseQuotientFeasible μ φ ε (fun l=>phaseBinCount label l/(n : ℝ)) (binEdgeMass G label) := by
  refine ⟨(normalized_phase_masses hn label).1,(normalized_phase_masses hn label).2,
    binEdgeMass_symm G label,?_,?_,binEdgeMass_degree hn G label μ hD,
    binEdgeMass_force_residual G h label φ ε hS,binEdgeMass_quotient_psd G h label φ ε hC⟩
  · intro l k
    exact (binEdgeMass_capacity G label l k).1
  · intro l k
    exact (binEdgeMass_capacity G label l k).2

end KuramotoCore.Round12.PhysicalDual

end

#print axioms KuramotoCore.Round12.PhysicalDual.localMinimum_phase_quotient
