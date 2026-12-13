import PhaseBinQuotient
import StrayWeights
import TinyCentering

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.PhysicalDual

open Projective TinyTrial

def zeroExtension {n : ℕ} (B : Finset (Fin n)) (v : Phase n) : Phase n :=
  fun i=>if i∈B then v i else 0

def restrictedForce {n : ℕ} (G : Graph n) (θ : Phase n)
    (B : Finset (Fin n)) (i : Fin n) : ℝ :=
  ∑ j∈B,closedEdge G i j*Real.sin (θ i-θ j)

def restrictedQuadratic {n : ℕ} (G : Graph n) (θ : Phase n)
    (B : Finset (Fin n)) (v : Phase n) : ℝ :=
  (1/2 : ℝ)*∑ i∈B,∑ j∈B,closedEdge G i j*Real.cos (θ i-θ j)*(v i-v j)^2

theorem restricted_closed_degree {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    (B : Finset (Fin n)) (i : Fin n) :
    (G.degree i : ℝ)+1-((outside B).card : ℝ)≤∑ j∈B,closedEdge G i j := by
  have hs := sum_main_add_outside B (fun j=>closedEdge G i j)
  rw [sum_closedEdge_eq_degree] at hs
  have hb : (∑ j∈outside B,closedEdge G i j)≤((outside B).card : ℝ) := by
    calc
      _ ≤ ∑ j∈outside B,(1 : ℝ) := Finset.sum_le_sum (fun j _=>closedEdge_le_one G i j)
      _ = _ := by simp
  linarith only [hs,hb]

theorem localMinimum_restricted_force {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (B : Finset (Fin n)) (i : Fin n) :
    |restrictedForce G θ B i|≤((outside B).card : ℝ) := by
  have hs := sum_main_add_outside B (fun j=>closedEdge G i j*Real.sin (θ i-θ j))
  rw [localMinimum_closed_row_force G h i] at hs
  have hb : |∑ j∈outside B,closedEdge G i j*Real.sin (θ i-θ j)|≤((outside B).card : ℝ) := by
    calc
      _ ≤ ∑ j∈outside B,|closedEdge G i j*Real.sin (θ i-θ j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j∈outside B,(1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _hj
        rw [abs_mul,abs_of_nonneg (closedEdge_nonneg G i j)]
        exact (mul_le_mul (closedEdge_le_one G i j) (Real.abs_sin_le_one _)
          (abs_nonneg _) (by norm_num)).trans (by norm_num)
      _ = _ := by simp
  unfold restrictedForce
  rw [show (∑ j∈B,closedEdge G i j*Real.sin (θ i-θ j))=
    -(∑ j∈outside B,closedEdge G i j*Real.sin (θ i-θ j)) by linarith only [hs],abs_neg]
  exact hb

theorem localMinimum_restricted_force_pairing {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (B : Finset (Fin n)) (v : Phase n) :
    |∑ i∈B,v i*restrictedForce G θ B i|≤((outside B).card : ℝ)*(∑ i∈B,|v i|) := by
  calc
    _ ≤ ∑ i∈B,|v i*restrictedForce G θ B i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i∈B,((outside B).card : ℝ)*|v i| := by
      apply Finset.sum_le_sum
      intro i _hi
      rw [abs_mul]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left
        (localMinimum_restricted_force G h B i) (abs_nonneg (v i))
    _ = _ := by rw [Finset.mul_sum]

theorem quadratic_zeroExtension {n : ℕ} (K : Fin n→Fin n→ℝ)
    (hK : ∀ i j,K i j=K j i) (B : Finset (Fin n)) (v : Phase n) :
    (∑ i,∑ j,K i j*(zeroExtension B v i-zeroExtension B v j)^2)=
      (∑ i∈B,∑ j∈B,K i j*(v i-v j)^2)+
        2*(∑ i∈B,∑ j∈outside B,K i j*(v i)^2) := by
  classical
  have hp (i j : Fin n) : K i j*(zeroExtension B v i-zeroExtension B v j)^2=
      (if i∈B then (if j∈B then K i j*(v i-v j)^2 else 0) else 0)+
      (if i∈B then (if j∈outside B then K i j*(v i)^2 else 0) else 0)+
      (if j∈B then (if i∈outside B then K j i*(v j)^2 else 0) else 0) := by
    by_cases hi : i∈B <;> by_cases hj : j∈B <;>
      simp [zeroExtension,outside,hi,hj,hK]
  simp_rw [hp]
  simp only [Finset.sum_add_distrib]
  have hs : (∑ i,∑ j,if j∈B then (if i∈outside B then K j i*(v j)^2 else 0) else 0)=
      ∑ i,∑ j,if i∈B then (if j∈outside B then K i j*(v i)^2 else 0) else 0 := by
    rw [Finset.sum_comm]
  rw [hs]
  simp only [Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_ite_irrel,Finset.sum_const_zero]
  ring

theorem hessian_zeroExtension {n : ℕ} (G : Graph n) (θ : Phase n)
    (B : Finset (Fin n)) (v : Phase n) :
    hessianForm G θ (zeroExtension B v)=restrictedQuadratic G θ B v+
      ∑ i∈B,∑ j∈outside B,closedEdge G i j*Real.cos (θ i-θ j)*(v i)^2 := by
  have hK (i j : Fin n) : closedEdge G i j*Real.cos (θ i-θ j)=
      closedEdge G j i*Real.cos (θ j-θ i) := by
    rw [closedEdge_symm G i j,← neg_sub (θ i) (θ j),Real.cos_neg]
  have hh := quadratic_zeroExtension (fun i j=>closedEdge G i j*Real.cos (θ i-θ j)) hK B v
  have ht := closed_trial_sum G θ (zeroExtension B v)
  simp only [mul_assoc] at hh
  rw [ht] at hh
  unfold restrictedQuadratic
  simp only [mul_assoc]
  nlinarith only [hh]

/-- Removing b vertices preserves PSD on the main set up to the explicit
diagonal error b times the squared trial norm. No stationarity of an induced
graph is assumed. -/
theorem localMinimum_restricted_quadratic {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (B : Finset (Fin n)) (v : Phase n) :
    -((outside B).card : ℝ)*(∑ i∈B,(v i)^2)≤restrictedQuadratic G θ B v := by
  have hp := localMinimum_hessian_nonneg G h (zeroExtension B v)
  rw [hessian_zeroExtension] at hp
  have hb : (∑ i∈B,∑ j∈outside B,closedEdge G i j*Real.cos (θ i-θ j)*(v i)^2)≤
      ((outside B).card : ℝ)*(∑ i∈B,(v i)^2) := by
    calc
      _ ≤ ∑ i∈B,∑ j∈outside B,(v i)^2 := by
        apply Finset.sum_le_sum
        intro i _hi
        apply Finset.sum_le_sum
        intro j _hj
        have hc : closedEdge G i j*Real.cos (θ i-θ j)≤1 := by
          exact (mul_le_mul_of_nonneg_left (Real.cos_le_one _) (closedEdge_nonneg G i j)).trans
            (by simpa only [mul_one] using closedEdge_le_one G i j)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (sq_nonneg (v i))
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  linarith only [hp,hb]

end KuramotoCore.Round12.PhysicalDual

end

#print axioms KuramotoCore.Round12.PhysicalDual.localMinimum_restricted_force
#print axioms KuramotoCore.Round12.PhysicalDual.localMinimum_restricted_quadratic
