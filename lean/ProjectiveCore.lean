import ProjectiveShiftAggregation

open scoped BigOperators

set_option maxHeartbeats 1000000

noncomputable section

namespace KuramotoCore.Round12.Projective

open ProjectiveMoments

def coreMoment (N d : ℝ) (X Y A B C : Fin 4 → ℝ) : ℝ :=
  (∑ r,((3*Y r-2*(Y (r+1)+Y (r+3))+5*(N-d-X (r+2)))*B r-
    3*(A r)^2-(B r)^2+A r*(C r+3*(B (r+1)-B (r+3)))+
    C r*(Y (r+1)-Y (r+3))))-4*(A 0+A 2)^2

theorem coreMoment_identity (N d : ℝ) (X Y A B C : Fin 4 → ℝ)
    (hcenter : (∑ r,A r)=0) :
    2*(∑ r,sameMomentTerm Y A B C r)+2*(∑ r,adjacentMomentTerm Y A B C r)+
      10*(∑ r,B r*(N-X (r+2)))-10*d*(∑ r,B r)=2*coreMoment N d X Y A B C := by
  rw [adjacentMomentSum_centered Y A B C hcenter]
  have h1 (r : Fin 4) : r+1=![1,2,3,0] r := by fin_cases r <;> decide
  have h2 (r : Fin 4) : r+2=![2,3,0,1] r := by fin_cases r <;> decide
  have h3 (r : Fin 4) : r+3=![3,0,1,2] r := by fin_cases r <;> decide
  simp only [coreMoment,fin4_sum,sameMomentTerm]
  simp [h1,h2,h3]
  ring

theorem weighted_opposite_group_sum {n : ℕ} (j : Fin n → Fin 4) (w a : Phase n) (N : ℝ) :
    (∑ i,w i*(a i)^2*(N-((quarterSet j (j i+2)).card : ℝ))) =
      ∑ r,groupMoment j w a r 2*(N-((quarterSet j (r+2)).card : ℝ)) := by
  rw [← sum_quarter_sets j]
  apply Finset.sum_congr rfl
  intro r hr
  calc
    _ = ∑ i ∈ quarterSet j r,w i*(a i)^2*(N-((quarterSet j (r+2)).card : ℝ)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ = _ := by
      rw [← Finset.sum_mul]
      rfl

theorem nonoppositeShiftedSum_sub_degree_eq_core {n : ℕ} (j : Fin n → Fin 4) (w a : Phase n) (d : ℝ)
    (hcenter : (∑ r,groupMoment j w a r 1)=0) :
    nonoppositeShiftedSum j w a-10*d*(∑ i,w i*(a i)^2) =
      2*coreMoment (n : ℝ) d (fun r=>((quarterSet j r).card : ℝ))
        (fun r=>groupMoment j w a r 0) (fun r=>groupMoment j w a r 1)
        (fun r=>groupMoment j w a r 2) (fun r=>groupMoment j w a r 3) := by
  rw [nonoppositeShiftedSum_eq,rawNonoppositeSum_eq_moments,weighted_opposite_group_sum]
  have hB : (∑ r,groupMoment j w a r 2)=(∑ i,w i*(a i)^2) := sum_quarter_moments j w a 2
  rw [← hB]
  exact coreMoment_identity (n : ℝ) d (fun r=>((quarterSet j r).card : ℝ))
    (fun r=>groupMoment j w a r 0) (fun r=>groupMoment j w a r 1)
    (fun r=>groupMoment j w a r 2) (fun r=>groupMoment j w a r 3) hcenter

theorem localMinimum_core_inequality {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    {θ : Phase n} (h : IsLocalMinimum G θ) (φ : ℝ) (j : Fin n → Fin 4)
    (hselected : ∀ i,Real.cos (offset θ φ j i)=QuarterCenter.c θ φ i)
    (hcenter : (∑ r,groupMoment j (QuarterCenter.c θ φ) (coordinate θ φ j) r 1)=0)
    (d : ℝ) (hdegree : ∀ i,d≤(G.degree i : ℝ)+1) :
    0≤coreMoment (n : ℝ) d (fun r=>((quarterSet j r).card : ℝ))
      (fun r=>groupMoment j (QuarterCenter.c θ φ) (coordinate θ φ j) r 0)
      (fun r=>groupMoment j (QuarterCenter.c θ φ) (coordinate θ φ j) r 1)
      (fun r=>groupMoment j (QuarterCenter.c θ φ) (coordinate θ φ j) r 2)
      (fun r=>groupMoment j (QuarterCenter.c θ φ) (coordinate θ φ j) r 3)+
      2*(∑ i,(coordinate θ φ j i)^2)^2 := by
  have hh := localMinimum_degree_envelope G h φ j hselected d hdegree
  rw [← selected_variance_identity θ φ j hselected,
    nonoppositeShiftedSum_sub_degree_eq_core j _ _ d hcenter] at hh
  linarith only [hh]

end KuramotoCore.Round12.Projective

end

#print axioms KuramotoCore.Round12.Projective.coreMoment_identity
#print axioms KuramotoCore.Round12.Projective.localMinimum_core_inequality
