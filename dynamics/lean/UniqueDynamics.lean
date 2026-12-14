import LiftedDynamics
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Uniqueness of the full-phase Kuramoto trajectory

Use the sup norm on Phase n. A phase difference is 2-Lipschitz, sine is
1-Lipschitz, and each vertex sums at most n terms. Grönwall uniqueness
on every compact forward time interval upgrades the explicit lifted
solution to the assertion for *every* solution of the same initial data.
-/

open Set Filter Topology MeasureTheory
open scoped NNReal
namespace Dynamics.Quarter

variable {n : ℕ}

theorem lipschitz_sine : LipschitzWith 1 Real.sin := by
  apply lipschitzWith_of_nnnorm_deriv_le Real.differentiable_sin
  intro x
  rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one,
    Real.norm_eq_abs, (Real.hasDerivAt_sin x).deriv]
  exact Real.abs_cos_le_one _

theorem torque_lipschitz (G : Graph n) :
    LipschitzWith ((n : ℝ≥0) * 2) (torque G) := by
  classical
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat]
  apply (dist_pi_le_iff (by positivity)).2
  intro i
  rw [torque_apply, torque_apply, Real.dist_eq, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _j : Fin n, 2 * dist x y := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j _
      by_cases hij : G.Adj i j
      · rw [if_pos hij, if_pos hij, ← Real.dist_eq]
        refine (lipschitz_sine.dist_le_mul _ _).trans ?_
        rw [NNReal.coe_one, one_mul, Real.dist_eq, show
          x j - x i - (y j - y i) = (x j - y j) - (x i - y i) by ring]
        apply (abs_sub _ _).trans
        rw [← Real.dist_eq, ← Real.dist_eq, two_mul]
        exact add_le_add (dist_le_pi_dist x y j) (dist_le_pi_dist x y i)
      · rw [if_neg hij, if_neg hij, sub_zero, abs_zero]
        positivity
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

theorem solution_unique {G : Graph n} {X Y : ℝ → Phase n}
    (hX : ∀ t : ℝ, 0 ≤ t → HasDerivAt X (torque G (X t)) t)
    (hY : ∀ t : ℝ, 0 ≤ t → HasDerivAt Y (torque G (Y t)) t)
    (h0 : X 0 = Y 0) : EqOn X Y (Ici 0) := by
  intro b hb
  have h : EqOn X Y (Icc 0 b) := by
    apply ODE_solution_unique (v := fun _ => torque G) (fun _ => torque_lipschitz G)
    · intro t ht
      exact (hX _ ht.1).continuousAt.continuousWithinAt
    · exact fun t ht => (hX _ ht.1).hasDerivWithinAt
    · intro t ht
      exact (hY _ ht.1).continuousAt.continuousWithinAt
    · exact fun t ht => (hY _ ht.1).hasDerivWithinAt
    · exact h0
  exact h (right_mem_Icc.mpr hb)

/-- A classical forward solution on the real lifts, with the specified
initial value. Values at negative times are irrelevant for uniqueness. -/
def Solves (G : Graph n) (θ : Phase n) (X : ℝ → Phase n) : Prop :=
  X 0 = θ ∧ ∀ t : ℝ, 0 ≤ t → HasDerivAt X (torque G (X t)) t

/-- Even the limiting point is common to all solutions with these data. -/
theorem all_phase_solutions_ae (hn : 0 < n)
    (μ : Measure (H n)) [μ.IsAddHaarMeasure]
    (ν : Measure (Phase n)) [ν.IsAddHaarMeasure]
    {G : Graph n} {f : ChartFlow (H n)}
    (hc : G.Connected) (hf : f.F = torqueField G 0)
    (law : ∀ s t x, f.φ s (f.φ t x) = f.φ (s+t) x)
    (diff : ∀ t, Differentiable ℝ (f.φ t))
    (conv : ∀ x, ∃ p, Tendsto (fun t => f.φ t x) atTop (𝓝 p))
    (hs : SquareSecants G f) (hflat : FlatOnlyFourth G) :
    ∀ᵐ θ ∂ν, (∃ X, Solves G θ X) ∧
      ∃ p : Phase n, Sync p ∧ ∀ X, Solves G θ X → Tendsto X atTop (𝓝 p) := by
  filter_upwards [full_phase_solution_ae hn μ ν hc hf law diff conv hs hflat]
    with θ hθ
  obtain ⟨Y,hY0,hY,p,hl,hp⟩ := hθ
  refine ⟨⟨Y,hY0,hY⟩,p,hp,?_⟩
  intro X hX
  have he := solution_unique hY hX.2 (hY0.trans hX.1.symm)
  exact hl.congr' ((eventually_ge_atTop (0 : ℝ)).mono (fun _ ht => he ht))

#print axioms torque_lipschitz
#print axioms solution_unique
#print axioms all_phase_solutions_ae
end Dynamics.Quarter
