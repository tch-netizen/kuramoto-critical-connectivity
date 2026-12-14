import SmoothEnergy
import SmoothODE
import UniqueDynamics
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Global flow and finite-time null pullbacks via backward Lipschitz estimates.
No differentiability in initial data is needed. -/
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace NNReal MeasureTheory

namespace Dynamics

/-- An additive Haar measure and Hausdorff measure in real dimension
have the same null sets. The backward maps need only be Lipschitz. -/
theorem lipschitz_pullbacks {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {φ : ℝ → E → E}
    (hi : ∀ x, φ 0 x = x) (hl : ∀ s t x, φ s (φ t x) = φ (s+t) x)
    (hb : ∀ t : ℝ, 0 ≤ t → ∃ K : ℝ≥0, LipschitzWith K (φ (-t))) :
    NullPullbacks μ φ := by
  let ν : Measure E := μH[Module.finrank ℝ E]
  haveI : ν.IsAddHaarMeasure := by unfold ν; infer_instance
  intro N A hA
  have hν := Measure.absolutelyContinuous_isAddHaarMeasure ν μ hA
  obtain ⟨K,hK⟩ := hb N (Nat.cast_nonneg _)
  have hn : ν (φ (-(N:ℝ)) '' A) = 0 := by
    refine le_antisymm ?_ bot_le
    have h := hK.hausdorffMeasure_image_le
      (d := (Module.finrank ℝ E : ℝ)) (Nat.cast_nonneg _) A
    unfold ν at hν
    rw [hν,mul_zero] at h
    exact h
  apply Measure.absolutelyContinuous_isAddHaarMeasure μ ν
  refine measure_mono_null ?_ hn
  intro x hx
  exact ⟨φ N x,hx, by rw [hl,neg_add_cancel,hi]⟩

namespace Quarter
variable {n : ℕ}

theorem torque_bounded (G : Graph n) (θ : Phase n) : ‖torque G θ‖ ≤ n := by
  classical
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)).mpr ?_
  intro i
  rw [torque_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin n, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases h : G.Adj i j
      · rw [if_pos h,Real.norm_eq_abs]
        exact Real.abs_sin_le_one _
      · simp [h]
    _ = n := by simp

theorem field_bounds (G : Graph n) :
    ∃ (K : ℝ≥0) (C : ℝ), LipschitzWith K (torqueField G 0) ∧
      ∀ x, ‖torqueField G 0 x‖ ≤ C := by
  obtain ⟨P,hP⟩ := (L n).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (L_injective n))
  let B : Phase n →L[ℝ] H n := P.toContinuousLinearMap
  let A : H n →L[ℝ] Phase n := (L n).toContinuousLinearMap
  have he : torqueField G 0 = B ∘ (torque G ∘ A) := by
    funext x
    have h : P (L n (torqueField G 0 x)) = torqueField G 0 x :=
      DFunLike.congr_fun hP _
    rw [L_torqueField,zero_add] at h
    exact h.symm
  rw [he]
  refine ⟨_,‖B‖ * n,B.lipschitz.comp ((torque_lipschitz G).comp A.lipschitz),?_⟩
  intro x
  exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (torque_bounded _ _) (norm_nonneg _))

theorem exists_graph_solution (G : Graph n) (x : H n) :
    ∃ X : ℝ → H n, X 0 = x ∧ ∀ t : ℝ, HasDerivAt X (torqueField G 0 (X t)) t := by
  obtain ⟨_,_,hL,hb⟩ := field_bounds G
  exact exists_global_solution hL hb x

def orbit (G : Graph n) (t : ℝ) (x : H n) :=
  (exists_graph_solution G x).choose t

theorem orbit_init (G : Graph n) (x : H n) : orbit G 0 x = x :=
  (exists_graph_solution G x).choose_spec.1

theorem orbit_ode (G : Graph n) (x : H n) (t : ℝ) :
    HasDerivAt (fun s => orbit G s x) (torqueField G 0 (orbit G t x)) t :=
  (exists_graph_solution G x).choose_spec.2 t

def graph_flow (G : Graph n) : ChartFlow (H n) := by
  let F := torqueField G 0
  have hc : ContDiff ℝ 2 F :=
    field_contDiff (potential_contDiff G) (potential_gradient G)
  have hJ : ContDiff ℝ 1 (fderiv ℝ F) := hc.fderiv_right (by norm_num)
  have hs := field_symm (potential_contDiff G) (potential_gradient G)
  have hl : ForwardLaw (orbit G) := by
    obtain ⟨_,_,hk,_⟩ := field_bounds G
    exact fun s t _ _ x => global_time_law hk _ (orbit_init G) (orbit_ode G) s t x
  exact {
    φ := orbit G
    F := F
    J := fderiv ℝ F
    H := fderiv ℝ (fderiv ℝ F)
    init := orbit_init G
    law := hl
    ode := fun x t _ => orbit_ode G x t
    dF := fun z => (hc.differentiable (by norm_num) z).hasFDerivAt
    dJ := fun z => (hJ.differentiable le_rfl z).hasFDerivAt
    cont := hJ.continuous_fderiv le_rfl
    symm := hs
    symmH := field_symmH (hJ.differentiable le_rfl) hs
  }

theorem graph_flow_velocity (G : Graph n) : (graph_flow G).F = torqueField G 0 := rfl

theorem graph_flow_ode (G : Graph n) (x : H n) (t : ℝ) :
    HasDerivAt (fun s => (graph_flow G).φ s x)
      ((graph_flow G).F ((graph_flow G).φ t x)) t :=
  orbit_ode G x t

theorem graph_flow_law (G : Graph n) (s t : ℝ) (x : H n) :
    (graph_flow G).φ s ((graph_flow G).φ t x) = (graph_flow G).φ (s+t) x := by
  obtain ⟨_,_,hk,_⟩ := field_bounds G
  exact global_time_law hk _ (orbit_init G) (orbit_ode G) s t x

theorem graph_flow_pullbacks (G : Graph n) (μ : Measure (H n)) [μ.IsAddHaarMeasure] :
    NullPullbacks μ (graph_flow G).φ := by
  obtain ⟨_,_,hk,_⟩ := field_bounds G
  exact lipschitz_pullbacks μ (graph_flow G).init (graph_flow_law G)
    (fun t ht => ⟨_,negative_time_lipschitz hk _ (orbit_init G) (orbit_ode G) ht⟩)

#print axioms field_bounds
#print axioms graph_flow
#print axioms graph_flow_law
#print axioms graph_flow_ode
#print axioms graph_flow_pullbacks
end Quarter
end Dynamics
