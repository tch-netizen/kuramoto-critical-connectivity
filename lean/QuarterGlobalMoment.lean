import GlobalMassCertificates
import OrderedMomentDihedral

open scoped BigOperators

namespace KuramotoCore.QuarterKernel

open OrderedMass

private theorem edge_left_identity (i : Fin 4) : edgeLeft i=i := by fin_cases i <;> rfl
private theorem edge_right_identity (i : Fin 4) : edgeRight i=i+1 := by fin_cases i <;> rfl

theorem ordered_global_moment_response (X lo hi t z C : Fin 4 → ℝ) (ω : ℝ)
    (hs : (∑ i,X i)=1) (hmax : ∀ i,X i≤X 0) (h13 : X 3≤X 1)
    (hn1 : ∀ i,(347/500:ℝ)≤X i+2*X (i+1))
    (hn3 : ∀ i,(347/500:ℝ)≤X i+2*X (i+3))
    (hlo : ∀ i,((347/500:ℝ)-X i)/2≤lo i)
    (hhi : ∀ i,hi i≤X (GlobalMassCertificates.smallNeighbor i))
    (hflow : ∀ i,X 0*((347/500:ℝ)-X 0)/2≤X i*X (i+1))
    (hf : MomentFeasible X lo hi t z C ω) : (101/100:ℝ)≤ω := by
  obtain ⟨s,r,hr,hrsum,hrep⟩ := ordered_mass_interpolation (347/500) X
    (by norm_num) hs hmax h13 hn1 hn3
  have hX : baryField (GlobalMassCertificates.massVertices s) r=X := by
    funext i
    rw [GlobalMassCertificates.bary_mass_eq,← hrep i]
  have hL : baryField (GlobalMassCertificates.lowerVertices s) r=
      (fun i => ((347/500:ℝ)-X i)/2) := by
    funext i
    rw [GlobalMassCertificates.bary_lower_eq s r hrsum,hX]
  have hU : baryField (GlobalMassCertificates.upperVertices s) r=
      (fun i => X (GlobalMassCertificates.smallNeighbor i)) := by
    funext i
    rw [GlobalMassCertificates.bary_upper_eq,hX]
  have hweak : MomentFeasible X (fun i => ((347/500:ℝ)-X i)/2)
      (fun i => X (GlobalMassCertificates.smallNeighbor i)) t z C ω := by
    obtain ⟨ht,hl,hu,hn,hcov,hcos,hsin⟩ := hf
    refine ⟨ht,?_,?_,hn,hcov,hcos,hsin⟩
    · intro i
      exact (mul_le_mul_of_nonneg_right (hlo i) (ht i)).trans (hl i)
    · intro i
      exact (hu i).trans (mul_le_mul_of_nonneg_right (hhi i) (ht i))
  apply GlobalMassCertificates.response_bound s r t z C ω hr hrsum
  · intro e
    rw [GlobalMassCertificates.flow,hX,hL,edge_left_identity,edge_right_identity]
    apply sub_nonneg.mpr
    nlinarith only [hflow e]
  · simpa only [hX,hL,hU] using hweak

theorem common_flow_neighbor_bounds (μ F : ℝ) (X : Fin 4 → ℝ)
    (hX : ∀ i,0<X i) (hF : ∀ i,X i*(μ-X i)/2≤F ∧ F≤X i*X (i+1)) :
    (∀ i,μ≤X i+2*X (i+1)) ∧ (∀ i,μ≤X i+2*X (i+3)) := by
  constructor
  · intro i
    have hh := (hF i).1.trans (hF i).2
    nlinarith only [hh,hX i]
  · intro i
    have hi : (i+3)+1=i := by fin_cases i <;> decide
    have hh := (hF i).1.trans (hF (i+3)).2
    rw [hi] at hh
    nlinarith only [hh,hX i]

theorem upper_neighbor_dihedral (X hi : Fin 4 → ℝ)
    (h1 : ∀ i,hi i≤X (i+1)) (h3 : ∀ i,hi i≤X (i+3)) (k : Fin 4) (b : Bool) :
    (∀ i,hi (dihedralIndex k b i)≤X (dihedralIndex k b (i+1))) ∧
    (∀ i,hi (dihedralIndex k b i)≤X (dihedralIndex k b (i+3))) := by
  constructor
  · intro i
    rcases dihedral_neighbors k i b with he | he
    · rw [he.1]
      exact h1 _
    · rw [he.1]
      exact h3 _
  · intro i
    rcases dihedral_neighbors k i b with he | he
    · rw [he.2]
      exact h3 _
    · rw [he.2]
      exact h1 _

/-- A full-domain response gap for the corrected shared-profile model.
All mass orders and all profile supports are covered. This is a moment-model
theorem; a physical finite-width transfer remains a separate obligation. -/
theorem global_moment_response_gap (X lo hi t z C : Fin 4 → ℝ) (F ω : ℝ)
    (hX : ∀ i,0<X i) (hs : (∑ i,X i)=1)
    (hF : ∀ i,X i*((347/500:ℝ)-X i)/2≤F ∧ F≤X i*X (i+1))
    (hlo : ∀ i,((347/500:ℝ)-X i)/2≤lo i)
    (hhi1 : ∀ i,hi i≤X (i+1)) (hhi3 : ∀ i,hi i≤X (i+3))
    (hf : MomentFeasible X lo hi t z C ω) : (101/100:ℝ)≤ω := by
  obtain ⟨k,b,hmax,h13⟩ := exists_ordered_dihedral X
  obtain ⟨hn1,hn3⟩ := common_flow_neighbor_bounds (347/500) F X hX hF
  obtain ⟨hd1,hd3⟩ := dihedral_neighbor_bounds (347/500) X hn1 hn3 k b
  obtain ⟨hu1,hu3⟩ := upper_neighbor_dihedral X hi hhi1 hhi3 k b
  have hfd := common_flow_dihedral (347/500) F X hF k b
  have hmodel := momentFeasible_dihedral k b X lo hi t z C ω hf
  apply ordered_global_moment_response
    (fun i => X (dihedralIndex k b i)) (fun i => lo (dihedralIndex k b i))
    (fun i => hi (dihedralIndex k b i)) (fun i => t (dihedralIndex k b i))
    (fun i => z (dihedralIndex k b i)) (fun i => C (dihedralEdgeIndex k b i)) ω
    (by rw [dihedral_sum,hs]) hmax h13 hd1 hd3 (fun i => hlo _)
  · intro i
    fin_cases i
    · exact hu3 0
    · exact hu1 1
    · exact hu1 2
    · exact hu3 3
  · intro i
    exact (hfd 0).1.trans (hfd i).2
  · exact hmodel

theorem no_global_moment_budgets (X lo hi t z C : Fin 4 → ℝ) (F ω : ℝ)
    (hX : ∀ i,0<X i) (hs : (∑ i,X i)=1)
    (hF : ∀ i,X i*((347/500:ℝ)-X i)/2≤F ∧ F≤X i*X (i+1))
    (hlo : ∀ i,((347/500:ℝ)-X i)/2≤lo i)
    (hhi1 : ∀ i,hi i≤X (i+1)) (hhi3 : ∀ i,hi i≤X (i+3))
    (hω : ω≤1) : ¬MomentFeasible X lo hi t z C ω := by
  intro hf
  have hh := global_moment_response_gap X lo hi t z C F ω hX hs hF hlo hhi1 hhi3 hf
  linarith only [hh,hω]

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.global_moment_response_gap
#print axioms KuramotoCore.QuarterKernel.no_global_moment_budgets
