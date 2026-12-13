import WeakMainSoftBounds
import QuarterParametricBudgets

open scoped BigOperators
namespace KuramotoCore.QuarterRepair
open Round12.TinyTrial QuarterKernel Round12.PhysicalDual Round12.WeakStray

def mainMask {n : ℕ} (G : Graph n) (B : Finset (Fin n)) : Graph n where
  Adj i j := i∈B ∧ j∈B ∧ G.Adj i j
  symm := fun _ _ h => ⟨h.2.1,h.1,G.symm h.2.2⟩
  loopless := fun i h => G.loopless i h.2.2

theorem mainMask_edge {n : ℕ} (G : Graph n) (B : Finset (Fin n)) (i j : Fin n) :
    edge (mainMask G B) i j=if i∈B then if j∈B then edge G i j else 0 else 0 := by
  classical
  by_cases hi : i∈B <;> by_cases hj : j∈B <;> simp [edge,mainMask,hi,hj]

theorem mainMask_edge_le {n : ℕ} (G : Graph n) (B : Finset (Fin n)) (i j : Fin n) :
    edge (mainMask G B) i j≤edge G i j := by
  rw [mainMask_edge]
  split_ifs <;> first | exact le_rfl | exact edge_nonneg G i j

theorem mainMask_opposite {n : ℕ} (G : Graph n) (B : Finset (Fin n)) (j : Fin n→Fin 4) :
    (∑a, fullOppositeRow (mainMask G B) j a)=oppositeCount G B j := by
  have he (a b : Fin n) :
      (if j b=j a+2 then edge (mainMask G B) a b else 0)=
        if a∈B then if b∈B then (if j b=j a+2 then edge G a b else 0) else 0 else 0 := by
    rw [mainMask_edge]
    split_ifs <;> rfl
  simp only [fullOppositeRow,he,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_mem,Finset.univ_inter,oppositeCount]

theorem mainMask_quadratic {n : ℕ} (G : Graph n) (B : Finset (Fin n)) (θ φ v : Phase n)
    (he : ∀i∈B,φ i=θ i) :
    restrictedQuadratic G θ B v=hessianForm (mainMask G B) φ v := by
  classical
  have hh : hessianForm (mainMask G B) φ v=
      (1/2:ℝ)*∑i,∑j,edge (mainMask G B) i j * Real.cos (φ i-φ j)*(v i-v j)^2 := by
    rw [hessian_eq_half_ordered_sum]
    simp only [edge,ite_mul,one_mul,zero_mul]
  rw [hh]
  simp only [mainMask_edge,ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_mem,Finset.univ_inter,restrictedQuadratic]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [he i hi,he j hj,Round12.Projective.closedEdge_eq_diag_add]
  by_cases h : i=j
  · subst j
    ring
  · rw [if_neg h,zero_add]

theorem masked_mass_sum {n : ℕ} (B : Finset (Fin n)) (u : Phase n) :
    (∑a,zeroExtension B u a)=∑a∈B,u a := by
  simp only [zeroExtension,Finset.sum_ite_mem,Finset.univ_inter]

theorem masked_l1 {n : ℕ} (B : Finset (Fin n)) (u : Phase n) :
    (∑a,|zeroExtension B u a|)=∑a∈B,|u a| := by
  simp only [zeroExtension,apply_ite abs,abs_zero,Finset.sum_ite_mem,Finset.univ_inter]

theorem masked_variance {n : ℕ} (B A : Finset (Fin n)) (u : Phase n) :
    variance A (zeroExtension B u)=variance (A ∩ B) u := by
  simp only [variance,zeroExtension,ite_pow,zero_pow (by decide : 2≠0),Finset.sum_ite_mem]

theorem masked_univ_variance {n : ℕ} (B : Finset (Fin n)) (u : Phase n) :
    variance Finset.univ (zeroExtension B u)=variance B u := by
  rw [masked_variance,Finset.univ_inter]

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.mainMask_quadratic
