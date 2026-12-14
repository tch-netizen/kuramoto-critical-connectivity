import QuarterEnergy

/-!
# Differential identities for the finite Kuramoto system

Directional derivatives are computed along actual phase-space lines, and
torque has the dynamical sign sin (neighbour - vertex). A separate identity
also gives the energy dissipation along any differentiable solution.
-/

noncomputable section
open Finset Real
namespace Dynamics.Quarter

variable {n : ℕ}

/-- The right hand side of the Kuramoto equation in the co-rotating frame. -/
def torque (G : Graph n) (θ : Phase n) : Phase n := by
  classical
  exact fun i => ∑ j, if G.Adj i j then sin (θ j - θ i) else 0

theorem torque_apply (G : Graph n) [DecidableRel G.Adj] (θ : Phase n) (i : Fin n) :
    torque G θ i = ∑ j, if G.Adj i j then sin (θ j - θ i) else 0 := by
  unfold torque
  apply sum_congr rfl
  intro j _
  by_cases h : G.Adj i j <;> simp [h]

/-- Reindexing the two endpoints of each undirected edge gives the negative
of the Euclidean pairing between the velocity and the test vector. -/
theorem first_eq_neg_dot_torque (G : Graph n) (θ v : Phase n) :
    first G θ v = -(∑ i, v i * torque G θ i) := by
  classical
  let P := fun i j => if i < j ∧ G.Adj i j then sin (θ i - θ j) * v i else 0
  let Q := fun i j => if i < j ∧ G.Adj i j then sin (θ i - θ j) * v j else 0
  have h1 : first G θ v = ∑ i, ∑ j, (P i j - Q i j) := by
    unfold first edges
    rw [sum_filter, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases h : i < j ∧ G.Adj i j <;> simp [P,Q,d,h,mul_sub]
  have h2 (i j : Fin n) :
      -(v i * (if G.Adj i j then sin (θ j - θ i) else 0)) = P i j - Q j i := by
    by_cases ha : G.Adj i j
    · rcases lt_or_gt_of_ne ha.ne with hij|hji
      · have hs : sin (θ j - θ i) = -sin (θ i - θ j) := by
          rw [← neg_sub (θ i) (θ j), sin_neg]
        simp [P, Q, ha, hij, not_lt_of_ge hij.le, hs, mul_comm]
      · simp [P, Q, ha, ha.symm, hji, not_lt_of_ge hji.le, mul_comm]
    · have hb : ¬G.Adj j i := fun h => ha h.symm
      simp [P, Q, ha, hb]
  rw [h1]
  simp only [torque_apply, mul_sum, ← sum_neg_distrib, h2, sum_sub_distrib]
  rw [sum_comm (f := fun i j => Q j i)]

theorem first_eq_zero_of_torque {G : Graph n} {θ : Phase n}
    (h : ∀ i, torque G θ i = 0) (v : Phase n) : first G θ v = 0 := by
  rw [first_eq_neg_dot_torque]
  simp [h]

theorem first_eq_zero_of_torque_sum {G : Graph n} [DecidableRel G.Adj] {θ : Phase n}
    (h : ∀ i, (∑ j, if G.Adj i j then sin (θ j - θ i) else 0) = 0)
    (v : Phase n) : first G θ v = 0 := by
  apply first_eq_zero_of_torque _ v
  intro i
  rw [torque_apply, h]

theorem sum_torque (G : Graph n) (θ : Phase n) : ∑ i, torque G θ i = 0 := by
  have h := first_eq_neg_dot_torque G θ (fun _ => 1)
  simpa [first, d] using h

/-- The first variation along a differentiable phase curve. -/
theorem energy_curve_deriv (G : Graph n) {z : ℝ → Phase n} {v : Phase n} {t : ℝ}
    (hz : ∀ i, HasDerivAt (fun s => z s i) (v i) t) :
    HasDerivAt (fun s => energy G (z s)) (first G (z t) v) t := by
  refine HasDerivAt.sum (u := edges G) (A := fun p s => 1 - cos (d (z s) p))
    (A' := fun p => sin (d (z t) p) * d v p) ?_
  intro p _
  simpa only [d, neg_mul, neg_neg] using
    (((hz p.1).sub (hz p.2)).cos.const_sub 1)

/-- Along a classical Kuramoto solution the instantaneous energy loss
is the sum of squares of the torques. -/
theorem dissipation (G : Graph n) {z : ℝ → Phase n} {t : ℝ}
    (hz : ∀ i, HasDerivAt (fun s => z s i) (torque G (z t) i) t) :
    HasDerivAt (fun s => energy G (z s)) (-(∑ i, (torque G (z t) i)^2)) t := by
  simpa only [first_eq_neg_dot_torque, sq] using energy_curve_deriv G hz

private theorem line_deriv (θ v : Phase n) (t : ℝ) (i : Fin n) :
    HasDerivAt (fun s : ℝ => (θ + s • v) i) (v i) t := by
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul] using
    (((hasDerivAt_id' t).mul_const (v i)).const_add (θ i))

theorem energy_deriv_at (G : Graph n) (θ v : Phase n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => energy G (θ + s • v)) (first G (θ + t • v) v) t :=
  energy_curve_deriv G (z := fun s => θ + s • v) (line_deriv θ v t)

theorem first_deriv_at (G : Graph n) (θ v : Phase n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => first G (θ + s • v) v) (second G (θ + t • v) v) t := by
  refine HasDerivAt.sum (u := edges G) (A := fun p s => sin (d (θ + s • v) p) * d v p)
    (A' := fun p => cos (d (θ + t • v) p) * (d v p)^2) ?_
  intro p _
  have h := line_deriv θ v t
  simpa only [d, sq, mul_assoc] using
    (((h p.1).sub (h p.2)).sin.mul_const (d v p))

theorem second_deriv_at (G : Graph n) (θ e v : Phase n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => second G (θ + s • e) v) (third G (θ + t • e) e v) t := by
  refine HasDerivAt.sum (u := edges G) (A := fun p s => cos (d (θ + s • e) p) * (d v p)^2)
    (A' := fun p => -sin (d (θ + t • e) p) * d e p * (d v p)^2) ?_
  intro p _
  have h := line_deriv θ e t
  exact ((h p.1).sub (h p.2)).cos.mul_const ((d v p)^2)

theorem energy_deriv (G : Graph n) (θ v : Phase n) :
    HasDerivAt (fun t : ℝ => energy G (θ + t • v)) (first G θ v) 0 := by
  simpa only [zero_smul, add_zero] using energy_deriv_at G θ v 0

theorem first_deriv (G : Graph n) (θ v : Phase n) :
    HasDerivAt (fun t : ℝ => first G (θ + t • v) v) (second G θ v) 0 := by
  simpa only [zero_smul, add_zero] using first_deriv_at G θ v 0

theorem second_deriv (G : Graph n) (θ e v : Phase n) :
    HasDerivAt (fun t : ℝ => second G (θ + t • e) v) (third G θ e v) 0 := by
  simpa only [zero_smul, add_zero] using second_deriv_at G θ e v 0

end Dynamics.Quarter

#print axioms Dynamics.Quarter.energy_deriv
#print axioms Dynamics.Quarter.first_deriv
#print axioms Dynamics.Quarter.second_deriv
#print axioms Dynamics.Quarter.first_eq_zero_of_torque_sum
#print axioms Dynamics.Quarter.sum_torque
#print axioms Dynamics.Quarter.dissipation
