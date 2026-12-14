import SevenWitness
import S7RationalBridge
import ExplicitCandidate

/-!
The same repaired seven-cluster templates and the same real algebraic
constant as the static argument. The conclusion keeps the strict gap
and gives a dynamical lower family without any analytic premise.
-/

namespace KuramotoCore.S7Analytic
open Dynamics.Quarter (StrictWitness)

theorem strict_witness_lt_candidate {r τ : ℝ} (hr : 0 < r)
    (hroot : S7Algebra.polynomial r=0) (hτ : τ < S7Algebra.candidateValue r) :
    ∃ N : ℕ, 2 ≤ N ∧ ∃ G : Graph N, τ ≤ connectivity G ∧ StrictWitness G := by
  obtain ⟨q,w,h,hq,_,hready⟩ := exists_rational_template hr hroot hτ
  obtain ⟨hd,hs,hp,hv,hc⟩ := hready
  apply RationalTemplate.strict_of_full_template
    (S7Rational.mass q) (S7Rational.density q w h) (phase w h)
    (rational_mass_positive q hq) (rational_mass_sum q hq) ?_ ?_
    (rational_density_symm q w h) (rational_density_diag q w h hq) ?_ 0 ?_ ?_
    (phase_notSynchronous (w:ℝ) (h:ℝ)) τ ?_
  · intro i j
    have ht := (hd i j).1
    rw [← S7Rational.cast_density] at ht
    exact_mod_cast ht
  · intro i j
    have ht := (hd i j).2
    rw [← S7Rational.cast_density] at ht
    exact_mod_cast ht
  · intro i
    simpa only [S7Rational.cast_mass,S7Rational.cast_density] using hs i
  · intro y hy hn
    rw [rational_quotient]
    exact hp y (grounded_nonconstant y hy hn)
  · intro i
    rw [rational_coefficient]
    exact hv i
  · intro i
    simpa only [S7Rational.cast_mass,S7Rational.cast_density,closedDegree] using hc i

end KuramotoCore.S7Analytic

namespace Dynamics.Quarter

/-- For each lower threshold, some finite graph above that threshold
has a nonsynchronous stationary phase with a positive grounded gap. -/
theorem lowerFamily_mu0 : LowerFamily KuramotoCore.S7Explicit.mu0 := by
  intro τ hτ
  obtain ⟨N,hN,G,hG,h⟩ := KuramotoCore.S7Analytic.strict_witness_lt_candidate
    KuramotoCore.S7Explicit.canonicalQ_spec.1
    KuramotoCore.S7Explicit.canonicalQ_spec.2.2 hτ
  exact ⟨N,hN,G,hG,h⟩

open Filter Topology

/-- Any realization of the physical flow on this witness graph has a
nonempty open basin in the original, uncentered phase space. For each of
these initial phases there is a classical solution, and every solution
from that phase has the same nonsynchronous limit. -/
theorem lower_open_basin_mu0 {τ : ℝ} (hτ : τ < KuramotoCore.S7Explicit.mu0) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ G : Graph n, τ ≤ density G ∧ StrictWitness G ∧
      ∀ f : ChartFlow (H n), f.F = torqueField G 0 →
        ∃ A : Set (Phase n), IsOpen A ∧ A.Nonempty ∧
          ∀ y ∈ A, (∃ X, Solves G y X) ∧
            ∃ p : Phase n, ¬Sync p ∧ ∀ X, Solves G y X → Tendsto X atTop (𝓝 p) := by
  obtain ⟨n,hn,G,hG,hw⟩ := lowerFamily_mu0 τ hτ
  refine ⟨n,hn,G,hG,hw,?_⟩
  intro f hf
  have hn' : 0 < n := by omega
  obtain ⟨θ,hz,hgap,hns⟩ := hw
  obtain ⟨A,ho,hθ,ha⟩ := open_nonsync_basin hn' hf hz hgap hns
  refine ⟨A,ho,⟨θ,hθ⟩,?_⟩
  intro y hy
  obtain ⟨p,hp,hnp⟩ := ha y hy
  have hsol : Solves G y (liftFlow hn' f y) :=
    ⟨liftFlow_zero hn' f y,liftFlow_ode hn' hf y⟩
  refine ⟨⟨_,hsol⟩,p,hnp,?_⟩
  intro X hX
  have h := solution_unique hsol.2 hX.2 (hsol.1.trans hX.1.symm)
  exact hp.congr' ((eventually_ge_atTop (0 : ℝ)).mono (fun _ ht => h ht))

end Dynamics.Quarter

#print axioms Dynamics.Quarter.lowerFamily_mu0
#print axioms Dynamics.Quarter.lower_open_basin_mu0
