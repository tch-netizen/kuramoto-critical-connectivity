import OrderedMassCoordinates

open scoped BigOperators

namespace KuramotoCore.QuarterKernel.OrderedMass

def dihedralIndex (k : Fin 4) (reflected : Bool) (i : Fin 4) : Fin 4 :=
  if reflected then k-i else k+i

theorem dihedralIndex_bijective (k : Fin 4) (reflected : Bool) :
    Function.Bijective (dihedralIndex k reflected) := by
  fin_cases k <;> cases reflected <;> decide

theorem dihedral_neighbors (k i : Fin 4) (b : Bool) :
    (dihedralIndex k b (i+1)=dihedralIndex k b i+1 ∧
      dihedralIndex k b (i+3)=dihedralIndex k b i+3) ∨
    (dihedralIndex k b (i+1)=dihedralIndex k b i+3 ∧
      dihedralIndex k b (i+3)=dihedralIndex k b i+1) := by
  fin_cases k <;> fin_cases i <;> cases b <;> decide

theorem dihedral_sum (f : Fin 4 → ℝ) (k : Fin 4) (b : Bool) :
    (∑ i,f (dihedralIndex k b i))=∑ i,f i := by
  exact Fintype.sum_bijective _ (dihedralIndex_bijective k b) _ _ (fun _ => rfl)

theorem exists_ordered_dihedral (X : Fin 4 → ℝ) :
    ∃ (k : Fin 4) (b : Bool),(∀ i,X (dihedralIndex k b i)≤X (dihedralIndex k b 0)) ∧
      X (dihedralIndex k b 3)≤X (dihedralIndex k b 1) := by
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ X
    (show (Finset.univ : Finset (Fin 4)).Nonempty from ⟨0,Finset.mem_univ 0⟩)
  by_cases h13 : X (k+3)≤X (k+1)
  · refine ⟨k,false,?_,h13⟩
    intro i
    simpa [dihedralIndex] using hk (k+i) (Finset.mem_univ _)
  · refine ⟨k,true,?_,?_⟩
    · intro i
      simpa [dihedralIndex] using hk (k-i) (Finset.mem_univ _)
    · change X (k-3)≤X (k-1)
      have h3 : k-3=k+1 := by fin_cases k <;> decide
      have h1 : k-1=k+3 := by fin_cases k <;> decide
      rw [h3,h1]
      exact (lt_of_not_ge h13).le

theorem dihedral_neighbor_bounds (μ : ℝ) (X : Fin 4 → ℝ)
    (hn1 : ∀ i,μ≤X i+2*X (i+1)) (hn3 : ∀ i,μ≤X i+2*X (i+3))
    (k : Fin 4) (b : Bool) :
    (∀ i,μ≤X (dihedralIndex k b i)+2*X (dihedralIndex k b (i+1))) ∧
    (∀ i,μ≤X (dihedralIndex k b i)+2*X (dihedralIndex k b (i+3))) := by
  constructor
  · intro i
    rcases dihedral_neighbors k i b with h | h
    · rw [h.1]
      exact hn1 _
    · rw [h.1]
      exact hn3 _
  · intro i
    rcases dihedral_neighbors k i b with h | h
    · rw [h.2]
      exact hn3 _
    · rw [h.2]
      exact hn1 _

/-- Every admissible mass vector has a dihedral representative in one of
the three tetrahedra; no extra ordering or symmetry assumption is imposed. -/
theorem exists_dihedral_mass_interpolation (μ : ℝ) (X : Fin 4 → ℝ) (hμ : μ<3/4)
    (hs : (∑ i,X i)=1)
    (hn1 : ∀ i,μ≤X i+2*X (i+1)) (hn3 : ∀ i,μ≤X i+2*X (i+3)) :
    ∃ (k : Fin 4) (b : Bool) (sector : Fin 3) (r : Fin 4 → ℝ),
      (∀ v,0≤r v) ∧ (∑ v,r v)=1 ∧
      (∀ i,X (dihedralIndex k b i)≤X (dihedralIndex k b 0)) ∧
      ∀ i,X (dihedralIndex k b i)=∑ v,r v*massVertex μ sector v i := by
  obtain ⟨k,b,hmax,h13⟩ := exists_ordered_dihedral X
  obtain ⟨h1,h3⟩ := dihedral_neighbor_bounds μ X hn1 hn3 k b
  obtain ⟨sector,r,hr,hsum,hrep⟩ := ordered_mass_interpolation μ
    (fun i => X (dihedralIndex k b i)) hμ (by rw [dihedral_sum,hs]) hmax h13 h1 h3
  exact ⟨k,b,sector,r,hr,hsum,hmax,hrep⟩

end KuramotoCore.QuarterKernel.OrderedMass

#print axioms KuramotoCore.QuarterKernel.OrderedMass.dihedralIndex_bijective
#print axioms KuramotoCore.QuarterKernel.OrderedMass.exists_dihedral_mass_interpolation
