import CriticalDynamics
import HessianNecessity

/-! Bridge between the two independently defined conventions. The force
has the opposite sign from the flow. Each Hessian counts an edge once. -/

namespace Dynamics.Quarter
variable {n : ℕ}

theorem delta_eq_minimumDegree (G : Graph n) : delta G = KuramotoCore.minimumDegree G := rfl

theorem density_eq_connectivity (G : Graph n) : density G = KuramotoCore.connectivity G := rfl

theorem second_eq_hessianForm (G : Graph n) (θ v : Phase n) :
    second G θ v = KuramotoCore.hessianForm G θ v := by
  classical
  unfold second edges
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  rfl

theorem sync_iff_synchronous (θ : Phase n) : Sync θ ↔ KuramotoCore.Synchronous θ := by
  constructor
  · intro h i j
    obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp (h i j)
    exact ⟨k,by simpa [mul_comm] using hk.symm⟩
  · intro h i j
    obtain ⟨k,hk⟩ := h i j
    apply (Real.cos_eq_one_iff _).mpr
    exact ⟨k,by simpa [mul_comm] using hk.symm⟩

theorem stationary_iff_force (G : Graph n) [DecidableRel G.Adj] (θ : Phase n) :
    Stationary G θ ↔ ∀ i, (∑ j, if G.Adj i j then Real.sin (θ i - θ j) else 0) = 0 := by
  have h (i : Fin n) :
      torque G θ i = -(∑ j, if G.Adj i j then Real.sin (θ i - θ j) else 0) := by
    rw [torque_apply, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : G.Adj i j
    · rw [if_pos h,if_pos h,← Real.sin_neg,neg_sub]
    · rw [if_neg h,if_neg h,neg_zero]
  simp only [Stationary, h, neg_eq_zero]

end Dynamics.Quarter

#print axioms Dynamics.Quarter.second_eq_hessianForm
#print axioms Dynamics.Quarter.sync_iff_synchronous
#print axioms Dynamics.Quarter.stationary_iff_force
