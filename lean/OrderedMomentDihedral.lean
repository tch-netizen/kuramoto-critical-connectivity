import OrderedMassDihedral
import QuarterMomentSymmetry

open scoped BigOperators

namespace KuramotoCore.QuarterKernel.OrderedMass

def rotateVector (k : Fin 4) (f : Fin 4 → ℝ) : Fin 4 → ℝ := fun i => f (k+i)

def dihedralEdgeIndex (k : Fin 4) (b : Bool) (i : Fin 4) : Fin 4 :=
  if b then k-i-1 else k+i

theorem rotateVector_eq_iterate (k : Fin 4) (f : Fin 4 → ℝ) :
    rotateVector k f=(rotate4^[k.val]) f := by
  fin_cases k <;> funext i <;> fin_cases i <;> rfl

theorem momentFeasible_rotate_iterate (k : ℕ) (X lo hi t z C : Fin 4 → ℝ) (ω : ℝ)
    (hf : MomentFeasible X lo hi t z C ω) :
    MomentFeasible ((rotate4^[k]) X) ((rotate4^[k]) lo) ((rotate4^[k]) hi)
      ((rotate4^[k]) t) ((rotate4^[k]) z) ((rotate4^[k]) C) ω := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    have hh := MomentFeasible.rotate _ _ _ _ _ _ ω ih
    simpa only [Function.iterate_succ_apply'] using hh

theorem momentFeasible_rotate_by (k : Fin 4) (X lo hi t z C : Fin 4 → ℝ) (ω : ℝ)
    (hf : MomentFeasible X lo hi t z C ω) :
    MomentFeasible (rotateVector k X) (rotateVector k lo) (rotateVector k hi)
      (rotateVector k t) (rotateVector k z) (rotateVector k C) ω := by
  simp only [rotateVector_eq_iterate]
  exact momentFeasible_rotate_iterate k.val X lo hi t z C ω hf

theorem reflect_rotate_vector (k : Fin 4) (f : Fin 4 → ℝ) :
    reflect4 (rotateVector k f)=(fun i => f (dihedralIndex k true i)) := by
  fin_cases k <;> funext i <;> fin_cases i <;> rfl

theorem reflect_rotate_edges (k : Fin 4) (f : Fin 4 → ℝ) :
    reflectEdges (rotateVector k f)=(fun i => f (dihedralEdgeIndex k true i)) := by
  fin_cases k <;> funext i <;> fin_cases i <;> rfl

/-- Dihedral ordering transports the complete coupled moment model,
including the distinct edge-covariance permutation under reflection. -/
theorem momentFeasible_dihedral (k : Fin 4) (b : Bool)
    (X lo hi t z C : Fin 4 → ℝ) (ω : ℝ) (hf : MomentFeasible X lo hi t z C ω) :
    MomentFeasible (fun i => X (dihedralIndex k b i))
      (fun i => lo (dihedralIndex k b i)) (fun i => hi (dihedralIndex k b i))
      (fun i => t (dihedralIndex k b i)) (fun i => z (dihedralIndex k b i))
      (fun i => C (dihedralEdgeIndex k b i)) ω := by
  have hh := momentFeasible_rotate_by k X lo hi t z C ω hf
  cases b with
  | false => exact hh
  | true =>
    have hr := MomentFeasible.reflect _ _ _ _ _ _ ω hh
    simpa only [reflect_rotate_vector,reflect_rotate_edges] using hr

theorem dihedral_edge_orientation (k i : Fin 4) (b : Bool) :
    dihedralIndex k b (i+1)=dihedralIndex k b i+1 ∨
      dihedralIndex k b i=dihedralIndex k b (i+1)+1 := by
  fin_cases k <;> fin_cases i <;> cases b <;> decide

theorem common_flow_dihedral (μ F : ℝ) (X : Fin 4 → ℝ)
    (hF : ∀ i,X i*(μ-X i)/2≤F ∧ F≤X i*X (i+1)) (k : Fin 4) (b : Bool) :
    ∀ i,X (dihedralIndex k b i)*(μ-X (dihedralIndex k b i))/2≤F ∧
      F≤X (dihedralIndex k b i)*X (dihedralIndex k b (i+1)) := by
  intro i
  refine ⟨(hF _).1,?_⟩
  rcases dihedral_edge_orientation k i b with he | he
  · rw [he]
    exact (hF _).2
  · calc
      F ≤ X (dihedralIndex k b (i+1))*X (dihedralIndex k b (i+1)+1) := (hF _).2
      _ = _ := by rw [← he]; ring

end KuramotoCore.QuarterKernel.OrderedMass

#print axioms KuramotoCore.QuarterKernel.OrderedMass.momentFeasible_dihedral
#print axioms KuramotoCore.QuarterKernel.OrderedMass.common_flow_dihedral
