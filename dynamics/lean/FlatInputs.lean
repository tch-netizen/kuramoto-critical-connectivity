import SevenPhysics
import Round12Exact

/-!
These inputs to the certificate transport describe a hypothetical stationary
point with PSD Hessian outside the fourfold-synchronous locus. Within
`Dynamics.Inputs`, the name `IsLocalMinimum` matches the certificate's naming
scheme only. No local minimality or higher-order condition is imposed.
-/

namespace Dynamics.Inputs
open KuramotoCore (Graph Phase Synchronous hessianForm cutCos)
open KuramotoCore.PhaseSymmetries (rotate)
open Dynamics.Quarter (Stationary second Fourth torque d)

def IsLocalMinimum {n : ℕ} (G : Graph n) (θ : Phase n) : Prop :=
  Stationary G θ ∧ (∀ v, 0 ≤ second G θ v) ∧ ¬ Fourth θ

theorem of_stationary {n : ℕ} {G : Graph n} {θ : Phase n}
    (hθ : Stationary G θ) (hpsd : ∀ v, 0 ≤ second G θ v) (hns : ¬ Fourth θ) :
    IsLocalMinimum G θ := ⟨hθ, hpsd, hns⟩

theorem not_fourfold_synchronous {n : ℕ} {G : Graph n} {θ : Phase n}
    (h : IsLocalMinimum G θ) : ¬ Synchronous (fun i => 4 * θ i) := by
  rw [← Quarter.sync_iff_synchronous]
  simpa only [Quarter.Sync, ← mul_sub] using h.2.2

theorem localMinimum_hessian_nonneg {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (v : Phase n) : 0 ≤ hessianForm G θ v := by
  rw [← Quarter.second_eq_hessianForm]
  exact h.2.1 v

/-- A cut indicator in the Hessian tests exactly the total cosine across the cut. -/
private theorem cutCos_nonneg {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (S : Finset (Fin n)) : 0 ≤ cutCos G θ S := by
  classical
  let u : Phase n := fun i => if i ∈ S then 1 else 0
  let F := fun i j => if i ∈ S ∧ j ∉ S ∧ G.Adj i j then Real.cos (θ i - θ j) else 0
  have hpair (i j : Fin n) :
      (if G.Adj i j then Real.cos (θ i - θ j) * (u i - u j)^2 else 0) =
        F i j + F j i := by
    have hrev : G.Adj j i ↔ G.Adj i j := G.adj_comm j i
    have he : Real.cos (θ j - θ i) = Real.cos (θ i - θ j) := by
      rw [← Real.cos_neg, neg_sub]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> by_cases ha : G.Adj i j <;>
      simp [F, u, hi, hj, hrev, ha, he]
  have hp := localMinimum_hessian_nonneg G h u
  rw [KuramotoCore.hessian_eq_half_ordered_sum] at hp
  simp_rw [hpair, Finset.sum_add_distrib] at hp
  rw [Finset.sum_comm (f := fun i j => F j i)] at hp
  change 0 ≤ ∑ i, ∑ j, F i j
  linarith only [hp]

theorem localMinimum_vertex_conditions {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    {θ : Phase n} (h : IsLocalMinimum G θ) (i : Fin n) :
    (∑ j : Fin n, if G.Adj i j then Real.sin (θ i - θ j) else 0) = 0 ∧
    0 ≤ ∑ j : Fin n, if G.Adj i j then Real.cos (θ i - θ j) else 0 := by
  refine ⟨(Quarter.stationary_iff_force G θ).mp h.1 i, ?_⟩
  rw [← KuramotoCore.cutCos_singleton]
  exact cutCos_nonneg G h {i}

theorem PhaseSymmetries.localMinimum_rotate_iff {n : ℕ} (G : Graph n) (θ : Phase n) (c : ℝ) :
    IsLocalMinimum G (rotate θ c) ↔ IsLocalMinimum G θ := by
  simp only [IsLocalMinimum, Stationary, torque, second, d, Fourth, rotate,
    add_sub_add_right_eq_sub]

theorem Round12.Projective.localMinimum_phase_neg {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) : IsLocalMinimum G (fun i => -θ i) := by
  have hsub (i j : Fin n) : -θ i - -θ j = -(θ i - θ j) := by ring
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have he : torque G (fun j => -θ j) i = -torque G θ i := by
      simp only [torque, hsub, Real.sin_neg, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases a : G.Adj i j <;> simp [a]
    rw [he, h.1 i, neg_zero]
  · simpa only [second, d, hsub, Real.cos_neg] using h.2.1
  · simpa only [Fourth, hsub, mul_neg, Real.cos_neg] using h.2.2

set_option linter.unusedVariables false in
theorem QuarterSupport.synchronous_of_fourfold_synchronous {n : ℕ} (G : Graph n)
    (hG : G.Preconnected) {θ : Phase n} (h : IsLocalMinimum G θ)
    (h4 : Synchronous (fun i => 4 * θ i)) : Synchronous θ :=
  (not_fourfold_synchronous h h4).elim

#print axioms of_stationary
#print axioms not_fourfold_synchronous
#print axioms localMinimum_vertex_conditions
#print axioms localMinimum_hessian_nonneg
#print axioms PhaseSymmetries.localMinimum_rotate_iff
#print axioms Round12.Projective.localMinimum_phase_neg
#print axioms QuarterSupport.synchronous_of_fourfold_synchronous
end Dynamics.Inputs
