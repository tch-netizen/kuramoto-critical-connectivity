import QuarterCubicPhysical

open scoped BigOperators

noncomputable section

namespace KuramotoCore.QuarterKernel

def weightedLaplacian {n : ℕ} (W : Fin n → Fin n → ℝ) (p : Fin n → ℝ)
    (i : Fin n) : ℝ := ∑ j,W i j*(p i-p j)

def weightedDirichlet {n : ℕ} (W : Fin n → Fin n → ℝ) (p : Fin n → ℝ) : ℝ :=
  (1/2 : ℝ)*∑ i,∑ j,W i j*(p i-p j)^2

theorem skew_difference_sum {n : ℕ} (K : Fin n → Fin n → ℝ)
    (hK : ∀ i j,K j i= -K i j) (p : Fin n → ℝ) :
    (1/2 : ℝ)*(∑ i,∑ j,K i j*(p i-p j))=∑ i,p i*(∑ j,K i j) := by
  have hs : (∑ i,∑ j,K i j*p j)= -(∑ i,∑ j,K i j*p i) := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ i,∑ j,-(K i j*p i) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        rw [hK]
        ring
      _ = _ := by simp only [Finset.sum_neg_distrib]
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  rw [hs]
  simp only [Finset.mul_sum]
  have hh : (∑ i,∑ j,K i j*p i)=∑ i,∑ j,p i*K i j := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hh]
  ring

theorem weightedDirichlet_eq_laplacian {n : ℕ} (W : Fin n → Fin n → ℝ)
    (hW : ∀ i j,W j i=W i j) (p : Fin n → ℝ) :
    weightedDirichlet W p=∑ i,p i*weightedLaplacian W p i := by
  have hh := skew_difference_sum (fun i j => W i j*(p i-p j))
    (fun i j => by dsimp only; rw [hW]; ring) p
  unfold weightedDirichlet weightedLaplacian
  convert hh using 1
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem weightedDirichlet_neg {n : ℕ} (W : Fin n → Fin n → ℝ) (p : Fin n → ℝ) :
    weightedDirichlet W (fun i => -p i)=weightedDirichlet W p := by
  unfold weightedDirichlet
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem quarter_pairSin_skew (a b : Fin 4) :
    QuarterSupport.pairSin b a= -QuarterSupport.pairSin a b := by
  unfold QuarterSupport.pairSin
  ring

theorem sine_cosine_square (a b : Fin 4) :
    QuarterSupport.pairSin a b*(QuarterSupport.quarterCos a-QuarterSupport.quarterCos b)^2=
      QuarterSupport.pairSin a b := by
  fin_cases a <;> fin_cases b <;>
    norm_num [QuarterSupport.pairSin,QuarterSupport.quarterCos,QuarterSupport.quarterSin]

theorem sine_sine_square (a b : Fin 4) :
    QuarterSupport.pairSin a b*(QuarterSupport.quarterSin a-QuarterSupport.quarterSin b)^2=
      QuarterSupport.pairSin a b := by
  fin_cases a <;> fin_cases b <;>
    norm_num [QuarterSupport.pairSin,QuarterSupport.quarterCos,QuarterSupport.quarterSin]

def quarterForce {n : ℕ} (W : Fin n → Fin n → ℝ) (label : Fin n → Fin 4)
    (i : Fin n) : ℝ := ∑ j,W i j*QuarterSupport.pairSin (label i) (label j)

def adjacentSecondCoefficient {n : ℕ} (W0 W1 : Fin n → Fin n → ℝ)
    (label : Fin n → Fin 4) (p q : Fin n → ℝ) (i j : Fin n) : ℝ :=
  -W1 i j*QuarterSupport.pairSin (label i) (label j)*(p i-p j)-
    W0 i j*QuarterSupport.pairSin (label i) (label j)*(q i-q j)

/-- The adjacent-edge part of the second-order Hessian coefficient has the same
diagonal on either opposite-quarter test. This is a finite algebraic identity
with explicit first-order stationarity, not an assertion that arbitrary graph
sequences possess differentiable expansions. -/
theorem adjacent_second_diagonal {n : ℕ}
    (W0 W1 L0 : Fin n → Fin n → ℝ) (label : Fin n → Fin 4)
    (p q x : Fin n → ℝ)
    (hW0 : ∀ i j,W0 j i=W0 i j) (hW1 : ∀ i j,W1 j i=W1 i j)
    (hL0 : ∀ i j,L0 j i=L0 i j)
    (hbase : ∀ i,quarterForce W0 label i=0)
    (hfirst : ∀ i,weightedLaplacian L0 p i+quarterForce W1 label i=0)
    (hx : ∀ i j,QuarterSupport.pairSin (label i) (label j)*(x i-x j)^2=
      QuarterSupport.pairSin (label i) (label j)) :
    weightedDirichlet (adjacentSecondCoefficient W0 W1 label p q) x=
      weightedDirichlet L0 p := by
  have hterm (i j : Fin n) : adjacentSecondCoefficient W0 W1 label p q i j*(x i-x j)^2=
      -(W1 i j*QuarterSupport.pairSin (label i) (label j)*(p i-p j))-
      W0 i j*QuarterSupport.pairSin (label i) (label j)*(q i-q j) := by
    unfold adjacentSecondCoefficient
    calc
      _ = -W1 i j*(p i-p j)*
          (QuarterSupport.pairSin (label i) (label j)*(x i-x j)^2)-
          W0 i j*(q i-q j)*
          (QuarterSupport.pairSin (label i) (label j)*(x i-x j)^2) := by ring
      _ = _ := by rw [hx]; ring
  have hk0 : ∀ i j,W0 j i*QuarterSupport.pairSin (label j) (label i)=
      -(W0 i j*QuarterSupport.pairSin (label i) (label j)) := by
    intro i j
    rw [hW0,quarter_pairSin_skew]
    ring
  have hk1 : ∀ i j,W1 j i*QuarterSupport.pairSin (label j) (label i)=
      -(W1 i j*QuarterSupport.pairSin (label i) (label j)) := by
    intro i j
    rw [hW1,quarter_pairSin_skew]
    ring
  have hs0 := skew_difference_sum _ hk0 q
  have hs1 := skew_difference_sum _ hk1 p
  change (1/2 : ℝ)*(∑ i,∑ j,W0 i j*QuarterSupport.pairSin (label i) (label j)*(q i-q j))=
    ∑ i,q i*quarterForce W0 label i at hs0
  change (1/2 : ℝ)*(∑ i,∑ j,W1 i j*QuarterSupport.pairSin (label i) (label j)*(p i-p j))=
    ∑ i,p i*quarterForce W1 label i at hs1
  simp_rw [hbase,mul_zero,Finset.sum_const_zero] at hs0
  have hf : ∀ i,quarterForce W1 label i= -weightedLaplacian L0 p i :=
    fun i => by linarith only [hfirst i]
  simp_rw [hf,mul_neg,Finset.sum_neg_distrib] at hs1
  rw [← weightedDirichlet_eq_laplacian L0 hL0 p] at hs1
  unfold weightedDirichlet at hs1
  unfold weightedDirichlet
  simp_rw [hterm,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
  linarith only [hs0,hs1]

theorem adjacent_second_cosine_diagonal {n : ℕ}
    (W0 W1 L0 : Fin n → Fin n → ℝ) (label : Fin n → Fin 4) (p q : Fin n → ℝ)
    (hW0 : ∀ i j,W0 j i=W0 i j) (hW1 : ∀ i j,W1 j i=W1 i j)
    (hL0 : ∀ i j,L0 j i=L0 i j)
    (hbase : ∀ i,quarterForce W0 label i=0)
    (hfirst : ∀ i,weightedLaplacian L0 p i+quarterForce W1 label i=0) :
    weightedDirichlet (adjacentSecondCoefficient W0 W1 label p q)
      (fun i => QuarterSupport.quarterCos (label i))=weightedDirichlet L0 p :=
  adjacent_second_diagonal W0 W1 L0 label p q _ hW0 hW1 hL0 hbase hfirst
    (fun i j => sine_cosine_square (label i) (label j))

/-- Completing the hard-mode square gives a necessary energy budget without
using an inverse or assuming invertibility on the full space. Existence of the
displayed response and the joint PSD hypothesis remain explicit. -/
theorem hard_response_budget {n : ℕ} (L : Fin n → Fin n → ℝ)
    (hL : ∀ i j,L j i=L i j) (coupling response : Fin n → ℝ) (diagonal : ℝ)
    (hresponse : ∀ i,weightedLaplacian L response i=coupling i)
    (hPSD : ∀ v,0 ≤ diagonal+2*(∑ i,coupling i*v i)+weightedDirichlet L v) :
    weightedDirichlet L response ≤ diagonal := by
  have he : (∑ i,coupling i*response i)=weightedDirichlet L response := by
    rw [weightedDirichlet_eq_laplacian L hL response]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hresponse]
    ring
  have hh := hPSD (fun i => -response i)
  simp_rw [mul_neg,Finset.sum_neg_distrib,weightedDirichlet_neg,he] at hh
  linarith only [hh]

end KuramotoCore.QuarterKernel

end

#print axioms KuramotoCore.QuarterKernel.adjacent_second_diagonal
#print axioms KuramotoCore.QuarterKernel.hard_response_budget
