import PhaseBinDual
import JointTrialMatrix

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.PhysicalDual

open Projective

def phaseBin {n m : ℕ} (label : Fin n → Fin m) (l : Fin m) : Finset (Fin n) :=
  Finset.univ.filter (fun i=>label i=l)

def binPairSum {n m : ℕ} (label : Fin n → Fin m) (F : Fin n → Fin n → ℝ)
    (l k : Fin m) : ℝ := ∑ i∈phaseBin label l,∑ j∈phaseBin label k,F i j

def binEdgeMass {n m : ℕ} (G : Graph n) (label : Fin n → Fin m)
    (l k : Fin m) : ℝ := binPairSum label (closedEdge G) l k/(n : ℝ)^2

theorem binPairSum_nonneg {n m : ℕ} (label : Fin n → Fin m) (F : Fin n → Fin n → ℝ)
    (hF : ∀ i j,0≤F i j) (l k : Fin m) : 0≤binPairSum label F l k := by
  exact Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>hF i j))

theorem binPairSum_symm {n m : ℕ} (label : Fin n → Fin m) (F : Fin n → Fin n → ℝ)
    (hF : ∀ i j,F i j=F j i) (l k : Fin m) :
    binPairSum label F l k=binPairSum label F k l := by
  unfold binPairSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _hj
  apply Finset.sum_congr rfl
  intro i _hi
  exact hF i j

theorem binPairSum_const {n m : ℕ} (label : Fin n → Fin m) (l k : Fin m) :
    binPairSum label (fun _ _=>(1 : ℝ)) l k=phaseBinCount label l*phaseBinCount label k := by
  simp [binPairSum,phaseBin,phaseBinCount]

theorem binPairSum_le_counts {n m : ℕ} (label : Fin n → Fin m) (F : Fin n → Fin n → ℝ)
    (hF : ∀ i j,F i j≤1) (l k : Fin m) :
    binPairSum label F l k≤phaseBinCount label l*phaseBinCount label k := by
  rw [← binPairSum_const label l k]
  exact Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>hF i j))

theorem binPairSum_row {n m : ℕ} (label : Fin n → Fin m) (F : Fin n → Fin n → ℝ)
    (l : Fin m) : (∑ k,binPairSum label F l k)=∑ i∈phaseBin label l,∑ j,F i j := by
  unfold binPairSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _hi
  exact label_grouped_sum label (F i)

theorem binPairSum_reweight {n m : ℕ} (label : Fin n → Fin m)
    (F : Fin n → Fin n → ℝ) (K : Fin m → Fin m → ℝ) :
    (∑ l,∑ k,binPairSum label F l k*K l k)=∑ i,∑ j,F i j*K (label i) (label j) := by
  simp only [binPairSum,phaseBin,Finset.sum_filter,Finset.sum_mul,ite_mul,zero_mul]
  have hp (l k : Fin m) (i : Fin n) :
      (if label i=l then ∑ j,if label j=k then F i j*K l k else 0 else 0)=
      ∑ j,if label i=l then (if label j=k then F i j*K l k else 0) else 0 := by
    by_cases hi : label i=l <;> simp [hi]
  simp_rw [hp]
  rw [sum_swap_four]
  apply Finset.sum_congr rfl
  intro i _hi
  apply Finset.sum_congr rfl
  intro j _hj
  simp

theorem binPairSum_row_reweight {n m : ℕ} (label : Fin n → Fin m)
    (F : Fin n → Fin n → ℝ) (K : Fin m → Fin m → ℝ) (l : Fin m) :
    (∑ k,binPairSum label F l k*K l k)=
      ∑ i∈phaseBin label l,∑ j,F i j*K l (label j) := by
  simp only [binPairSum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _hi
  have he : (∑ k,∑ j∈phaseBin label k,F i j*K l k)=
      ∑ k,∑ j∈phaseBin label k,F i j*K l (label j) := by
    apply Finset.sum_congr rfl
    intro k _hk
    apply Finset.sum_congr rfl
    intro j hj
    rw [(Finset.mem_filter.mp hj).2]
  rw [he]
  exact label_grouped_sum label (fun j=>F i j*K l (label j))

theorem binEdgeMass_symm {n m : ℕ} (G : Graph n) (label : Fin n → Fin m) (l k : Fin m) :
    binEdgeMass G label l k=binEdgeMass G label k l := by
  unfold binEdgeMass
  rw [binPairSum_symm label (closedEdge G) (closedEdge_symm G)]

theorem binEdgeMass_capacity {n m : ℕ} (G : Graph n) (label : Fin n → Fin m) (l k : Fin m) :
    0≤binEdgeMass G label l k ∧
    binEdgeMass G label l k≤(phaseBinCount label l/(n : ℝ))*(phaseBinCount label k/(n : ℝ)) := by
  constructor
  · exact div_nonneg (binPairSum_nonneg label (closedEdge G) (closedEdge_nonneg G) l k)
      (sq_nonneg _)
  · have hh := div_le_div_of_nonneg_right
      (binPairSum_le_counts label (closedEdge G) (closedEdge_le_one G) l k) (sq_nonneg (n : ℝ))
    convert hh using 1
    simp only [div_eq_mul_inv,inv_pow]
    ring

theorem binEdgeMass_reweight {n m : ℕ} (G : Graph n) (label : Fin n → Fin m)
    (K : Fin m → Fin m → ℝ) :
    (∑ l,∑ k,binEdgeMass G label l k*K l k)=
      (∑ i,∑ j,closedEdge G i j*K (label i) (label j))/(n : ℝ)^2 := by
  unfold binEdgeMass
  have hp (l k : Fin m) : binPairSum label (closedEdge G) l k/(n : ℝ)^2*K l k=
      (binPairSum label (closedEdge G) l k*K l k)/(n : ℝ)^2 := by ring
  simp_rw [hp]
  simp_rw [← Finset.sum_div]
  rw [binPairSum_reweight]

theorem binEdgeMass_row_reweight {n m : ℕ} (G : Graph n) (label : Fin n → Fin m)
    (K : Fin m → Fin m → ℝ) (l : Fin m) :
    (∑ k,binEdgeMass G label l k*K l k)=
      (∑ i∈phaseBin label l,∑ j,closedEdge G i j*K l (label j))/(n : ℝ)^2 := by
  unfold binEdgeMass
  have hp (k : Fin m) : binPairSum label (closedEdge G) l k/(n : ℝ)^2*K l k=
      (binPairSum label (closedEdge G) l k*K l k)/(n : ℝ)^2 := by ring
  simp_rw [hp]
  rw [← Finset.sum_div,binPairSum_row_reweight]

theorem binEdgeMass_degree {n m : ℕ} (hn : 0<n) (G : Graph n) [DecidableRel G.Adj]
    (label : Fin n → Fin m) (μ : ℝ) (hD : ∀ i,μ*(n : ℝ)≤(G.degree i : ℝ)+1)
    (l : Fin m) : μ*(phaseBinCount label l/(n : ℝ))≤∑ k,binEdgeMass G label l k := by
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have hrow : μ*(n : ℝ)*phaseBinCount label l≤
      ∑ i∈phaseBin label l,∑ j,closedEdge G i j := by
    calc
      _ = ∑ _i∈phaseBin label l,μ*(n : ℝ) := by
        simp [phaseBinCount,phaseBin,mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun i _=>by rw [sum_closedEdge_eq_degree];exact hD i)
  have hh := div_le_div_of_nonneg_right hrow (sq_nonneg (n : ℝ))
  have he : μ*(n : ℝ)*phaseBinCount label l/(n : ℝ)^2=
      μ*(phaseBinCount label l/(n : ℝ)) := by
    field_simp [ne_of_gt hnR]
    ring
  rw [he] at hh
  simpa only [binEdgeMass,← Finset.sum_div,binPairSum_row] using hh

end KuramotoCore.Round12.PhysicalDual

end

#print axioms KuramotoCore.Round12.PhysicalDual.binEdgeMass_capacity
#print axioms KuramotoCore.Round12.PhysicalDual.binEdgeMass_degree
