import ProjectiveParameterDegree
import ProjectiveCubicMomentExpansion
import ProjectiveCore

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.Projective

open ProjectiveMoments

def nonoppositeCubicDifference {n : ℕ} (k : ℝ) (j : Fin n → Fin 4) (w a : Phase n) : ℝ :=
  ∑ i,∑ l,if j l=j i+2 then 0 else
    w i*w l*(numerator (j i) (j l) k (a i) (a l)-numerator (j i) (j l) 0 (a i) (a l))

theorem nonoppositeCubicDifference_blocks {n : ℕ} (k : ℝ) (j : Fin n → Fin 4) (w a : Phase n) :
    nonoppositeCubicDifference k j w a =
      (∑ r,∑ i ∈ quarterSet j r,∑ l ∈ quarterSet j r,
        w i*w l*(numerator r r k (a i) (a l)-numerator r r 0 (a i) (a l)))+
      2*∑ r,∑ i ∈ quarterSet j r,∑ l ∈ quarterSet j (r+1),
        w i*w l*(numerator r (r+1) k (a i) (a l)-numerator r (r+1) 0 (a i) (a l)) := by
  classical
  let M := fun r s => ∑ i ∈ quarterSet j r,∑ l ∈ quarterSet j s,
    w i*w l*(numerator r s k (a i) (a l)-numerator r s 0 (a i) (a l))
  have hM (r s : Fin 4) : M r s=M s r := by
    dsimp [M]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l hl
    apply Finset.sum_congr rfl
    intro i hi
    rw [numerator_symm r s k,numerator_symm r s 0]
    ring
  have he : nonoppositeCubicDifference k j w a=∑ r,∑ s,if s=r+2 then 0 else M r s := by
    unfold nonoppositeCubicDifference
    rw [grouped_pair_sum j (fun r s i l=>if s=r+2 then 0 else
      w i*w l*(numerator r s k (a i) (a l)-numerator r s 0 (a i) (a l)))]
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro s hs
    by_cases hop : s=r+2
    · simp [hop]
    · simp [hop,M]
  rw [he,nonopposite_matrix_sum M hM]

theorem nonoppositeCubicDifference_eq {n : ℕ} (k : ℝ) (j : Fin n → Fin 4) (w a : Phase n) :
    nonoppositeCubicDifference k j w a = 2*k*cubicMomentCorrection
      (fun r=>groupMoment j w a r 0) (fun r=>groupMoment j w a r 1)
      (fun r=>groupMoment j w a r 3) (fun r=>groupMoment j w a r 4) := by
  rw [nonoppositeCubicDifference_blocks]
  simp_rw [same_cubic_block_sum,adjacent_cubic_block_sum]
  have h1 (r : Fin 4) : r+1=![1,2,3,0] r := by fin_cases r <;> decide
  have h3 (r : Fin 4) : r+3=![3,0,1,2] r := by fin_cases r <;> decide
  simp only [cubicMomentCorrection,fin4_sum,groupMoment]
  simp [h1,h3]
  ring

theorem nonoppositeParameterSum_eq {n : ℕ} (k : ℝ) (j : Fin n → Fin 4) (w a : Phase n) :
    nonoppositeParameterSum k j w a=nonoppositeShiftedSum j w a+
      2*k*cubicMomentCorrection
        (fun r=>groupMoment j w a r 0) (fun r=>groupMoment j w a r 1)
        (fun r=>groupMoment j w a r 3) (fun r=>groupMoment j w a r 4) := by
  rw [← nonoppositeCubicDifference_eq]
  unfold nonoppositeParameterSum nonoppositeShiftedSum nonoppositeCubicDifference
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l hl
  by_cases hop : j l=j i+2
  · simp only [if_pos hop,zero_add]
  · simp only [if_neg hop,parameterShiftedPair,shiftedPair]
    ring

theorem localMinimum_parameter_core_inequality {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    {θ : Phase n} (h : IsLocalMinimum G θ) (φ : ℝ) (j : Fin n → Fin 4)
    (hselected : ∀ i,Real.cos (offset θ φ j i)=QuarterCenter.c θ φ i)
    (hcenter : (∑ r,groupMoment j (QuarterCenter.c θ φ) (coordinate θ φ j) r 1)=0)
    {k ca co : ℝ} (hc : NumeratorEnvelope k ca co)
    (d : ℝ) (hdegree : ∀ i,d≤(G.degree i : ℝ)+1) :
    0≤coreMoment (n : ℝ) d (fun r=>((quarterSet j r).card : ℝ))
      (fun r=>groupMoment j (QuarterCenter.c θ φ) (coordinate θ φ j) r 0)
      (fun r=>groupMoment j (QuarterCenter.c θ φ) (coordinate θ φ j) r 1)
      (fun r=>groupMoment j (QuarterCenter.c θ φ) (coordinate θ φ j) r 2)
      (fun r=>groupMoment j (QuarterCenter.c θ φ) (coordinate θ φ j) r 3)+
      k*cubicMomentCorrection
        (fun r=>groupMoment j (QuarterCenter.c θ φ) (coordinate θ φ j) r 0)
        (fun r=>groupMoment j (QuarterCenter.c θ φ) (coordinate θ φ j) r 1)
        (fun r=>groupMoment j (QuarterCenter.c θ φ) (coordinate θ φ j) r 3)
        (fun r=>groupMoment j (QuarterCenter.c θ φ) (coordinate θ φ j) r 4)+
      topologyRemainder ca co j (coordinate θ φ j) := by
  have hh := localMinimum_parameter_degree_envelope G h φ j hselected hc d hdegree
  rw [nonoppositeParameterSum_eq,← selected_variance_identity θ φ j hselected] at hh
  have he := nonoppositeShiftedSum_sub_degree_eq_core j (QuarterCenter.c θ φ)
    (coordinate θ φ j) d hcenter
  linarith only [hh,he]

end KuramotoCore.Round12.Projective

end

#print axioms KuramotoCore.Round12.Projective.nonoppositeCubicDifference_eq
#print axioms KuramotoCore.Round12.Projective.localMinimum_parameter_core_inequality
