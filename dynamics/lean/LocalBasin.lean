import ConeFlow
import ConeNull

/-! Local nullity for a differentiable vector field on a convex chart.
We use the scalar mean value theorem on a chord. No integral of the
Jacobian, measurability of the basin, or smooth dependence on initial
conditions is assumed in this local result. -/

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace
namespace Dynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A scalar chord can be evaluated at a *single* intermediate point. -/
theorem chord_mvt {s : Set E} (cv : Convex ℝ s)
    {F : E → E} {J : E → E →L[ℝ] E}
    (hJ : ∀ z ∈ s, HasFDerivAt F (J z) z)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) (v : E) :
    ∃ z ∈ s, ⟪v, F x - F y⟫_ℝ = ⟪v, J z (x-y)⟫_ℝ := by
  let g : E →L[ℝ] ℝ := innerSL ℝ v
  have hg : ∀ z ∈ s, HasFDerivWithinAt (fun a => g (F a)) (g.comp (J z)) s z :=
    fun z hz => (g.hasFDerivAt.comp z (hJ z hz)).hasFDerivWithinAt
  obtain ⟨z,hz,ha⟩ := domain_mvt hg cv hy hx
  exact ⟨z, cv.segment_subset hy hx hz, show g (F x - F y) = g (J z (x-y)) from
      (map_sub g _ _).trans ha⟩

/-- If a cone inequality holds on the Jacobian everywhere in the chart,
two trajectories which stay there and converge to the same point have
no positive initial separation in the cone quadratic form. -/
theorem chord_comparison {s : Set E} (cv : Convex ℝ s)
    {F : E → E} {J : E → E →L[ℝ] E}
    (hJ : ∀ z ∈ s, HasFDerivAt F (J z) z)
    {R : E →L[ℝ] E} (hR : ∀ x y : E, ⟪R x,y⟫_ℝ = ⟪x,R y⟫_ℝ)
    (gap : ∀ z ∈ s, ∀ d : E, 0 < coneL R d → 0 ≤ ⟪R d, J z d⟫_ℝ)
    {X Y : ℝ → E} {p : E}
    (hx : ∀ t : ℝ, 0 ≤ t → X t ∈ s ∧ HasDerivAt X (F (X t)) t)
    (hy : ∀ t : ℝ, 0 ≤ t → Y t ∈ s ∧ HasDerivAt Y (F (Y t)) t)
    (lx : Tendsto X atTop (𝓝 p)) (ly : Tendsto Y atTop (𝓝 p)) :
    coneL R (X 0 - Y 0) ≤ 0 := by
  let D : ℝ → E := fun t => X t - Y t
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt D (F (X t) - F (Y t)) t :=
    (hx t ht).2.sub (hy t ht).2
  apply cone_nonpos_of_tendsto (f := fun t => coneL R (D t))
  · exact (coneL_continuous R).comp_continuousOn
      (show ContinuousOn D (Ici 0) from fun t ht => (hd t ht).continuousAt.continuousWithinAt)
  · intro t ht hpos
    obtain ⟨z,hz,h⟩ := chord_mvt cv hJ (hx t ht.le).1 (hy t ht.le).1 (R (D t))
    have hb : 0 ≤ ⟪R (D t), F (X t) - F (Y t)⟫_ℝ := (gap z hz (D t) hpos).trans h.ge
    have hr : HasDerivAt (fun a => R (D a)) (R (F (X t) - F (Y t))) t :=
      R.hasFDerivAt.comp_hasDerivAt t (hd t ht.le)
    refine ⟨_, ?_, hr.inner ℝ (hd t ht.le)⟩
    change 0 ≤ ⟪R (D t), F (X t) - F (Y t)⟫_ℝ + ⟪R (F (X t) - F (Y t)), D t⟫_ℝ
    rw [hR (F (X t) - F (Y t)), real_inner_comm (R (D t)) (F (X t) - F (Y t))]
    exact add_nonneg hb hb
  · have h := lx.sub ly
    rw [sub_self] at h
    have hu := ((coneL_continuous R).tendsto 0).comp h
    rw [coneL_zero] at hu
    exact hu

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem coneL_null (μ : Measure E) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {R : E →L[ℝ] E} {u : E} (hu : 0 < coneL R u)
    {a : Set E} (ha : ∀ x ∈ a, ∀ y ∈ a, coneL R (x-y) ≤ 0) : μ a = 0 := by
  refine cone_null μ (P := fun d => coneL R d ≤ 0) u
    (isClosed_le (coneL_continuous R) continuous_const) ha ?_
  intro t ht
  by_contra h
  have hp := mul_pos (sq_pos_of_ne_zero h) hu
  have he : coneL R (t • u) = t^2 * coneL R u := by
    simp only [coneL, map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  exact (not_lt_of_ge ht) (he.symm ▸ hp : 0 < coneL R (t • u))

theorem local_basin_null (μ : Measure E) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {s : Set E} (cv : Convex ℝ s) {F : E → E} {J : E → E →L[ℝ] E}
    (hJ : ∀ z ∈ s, HasFDerivAt F (J z) z)
    {R : E →L[ℝ] E} (hR : ∀ x y : E, ⟪R x,y⟫_ℝ = ⟪x,R y⟫_ℝ)
    {u : E} (hu : 0 < coneL R u)
    (gap : ∀ z ∈ s, ∀ d : E, 0 < coneL R d → 0 ≤ ⟪R d, J z d⟫_ℝ)
    (p : E) :
    μ { x | ∃ X : ℝ → E, X 0 = x ∧ Tendsto X atTop (𝓝 p) ∧
      ∀ t : ℝ, 0 ≤ t → X t ∈ s ∧ HasDerivAt X (F (X t)) t } = 0 := by
  apply coneL_null μ hu
  rintro x ⟨X,rfl,lx,hx⟩ y ⟨Y,rfl,ly,hy⟩
  exact chord_comparison cv hJ hR gap hx hy lx ly

#print axioms local_basin_null
end Dynamics
