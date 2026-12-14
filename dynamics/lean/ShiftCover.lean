import KernelBasin
import ShiftGap
import ShiftBasin

/-! Two applications of the same shifted quadratic form. A positive shift
deals with all endpoints with an unstable linear direction. A negative
shift rules out every positive-measure family converging exponentially to
an equilibrium with a nontrivial kernel, regardless of convergence rate. -/

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace
namespace Dynamics.ChartFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ChartFlow E)

def Unstable := {p : E | ∃ u : E, 0 < ⟪u,f.J p u⟫_ℝ}
def Fast := {x : E | Tendsto (fun t => f.φ t x) atTop (𝓝 0) ∧
    ∃ a : ℝ, 0 < a ∧ Tendsto (fun t : ℝ => Real.exp (a*t) • f.φ t x) atTop (𝓝 0)}

theorem shifted_fast (x : E) {a b : ℝ} (hab : b < a)
    (h : Tendsto (fun t : ℝ => Real.exp (a*t) • f.φ t x) atTop (𝓝 0))
    (N : ℕ) :
    Tendsto (fun t : ℝ => Real.exp (b*t) • f.φ t (f.φ (N:ℝ) x)) atTop (𝓝 0) := by
  have ht := h.comp (tendsto_atTop_add_const_right atTop (N:ℝ) tendsto_id)
  have hg : Tendsto (fun t : ℝ => (b-a)*t - a*N) atTop atBot := by
    apply tendsto_atBot.mpr
    intro y
    have hr : Tendsto (fun t : ℝ => (b-a)*t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hab)
    filter_upwards [hr.eventually (eventually_le_atBot (y + a*N))] with t h
    exact sub_le_iff_le_add.mpr h
  have hh := (Real.tendsto_exp_atBot.comp hg).smul ht
  rw [zero_smul] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht'
  change Real.exp ((b-a)*t - a*N) • (Real.exp (a*(t+N)) • f.φ (t+N) x) =
    Real.exp (b*t) • f.φ t (f.φ (N:ℝ) x)
  rw [f.law _ _ ht' (Nat.cast_nonneg _), smul_smul, ← Real.exp_add]
  ring_nf

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [SigmaFinite μ] [μ.IsAddLeftInvariant]

theorem unstable_trap (p : E) (hp : p ∈ f.Unstable) :
    ∃ r : ℝ, 0 < r ∧ μ {x | ∀ t : ℝ, 0 ≤ t → f.φ t x ∈ Metric.ball p r} = 0 := by
  obtain ⟨v,hv⟩ := hp
  obtain ⟨b,hb,hb'⟩ := exists_between (div_pos hv (show 0 < ‖v‖^2 by
    have hv' : v ≠ 0 := by intro h; simp [h] at hv
    exact sq_pos_of_pos (norm_pos_iff.mpr hv')))
  have hm : b * ‖v‖^2 < ⟪v,f.J p v⟫_ℝ :=
    (lt_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr (by intro h; simp [h] at hv)))).mp hb'
  obtain ⟨c,hc,R,hR,⟨u,hu⟩,r,hr,hg⟩ := exists_shift_gap
    (continuous_iff_continuousAt.mpr fun z => (f.dJ z).continuousAt) (f.symm p) hb ⟨v,hm⟩
  refine ⟨r,hr,measure_mono_null ?_
    (ordinary_trap_null μ (fun z _ => f.dF z) hR hu hc.1 hg)⟩
  intro x hx
  exact ⟨fun t => f.φ t x,f.init x,fun t ht => ⟨hx t ht,f.ode x t ht⟩⟩

theorem unstable_basin_null (hp : NullPullbacks μ f.φ) :
    μ {x | ∃ p ∈ f.Unstable, Tendsto (fun t => f.φ t x) atTop (𝓝 p)} = 0 := by
  choose r hr hn using (fun p : f.Unstable => f.unstable_trap μ p p.property)
  refine endpoint_cover_null μ f.φ f.law hp f.Unstable (fun p : f.Unstable =>
    Metric.ball p.val (r p)) (fun _ => Metric.isOpen_ball) ?_ hn
  exact fun p h => mem_iUnion.mpr ⟨⟨p,h⟩,Metric.mem_ball_self (hr ⟨p,h⟩)⟩

theorem fast_trap (hk : ∃ u : E, u ≠ 0 ∧ f.J 0 u = 0) (a : ℝ) (ha : 0 < a) :
    ∃ (b : ℝ) (T : Set E), b < a ∧ μ T = 0 ∧
      ∀ x ∈ f.Fast, ∀ l : ℝ, b < l →
      Tendsto (fun t : ℝ => Real.exp (l*t) • f.φ t x) atTop (𝓝 0) →
      ∃ N : ℕ, f.φ (N:ℝ) x ∈ T := by
  obtain ⟨v,hv,hk'⟩ := hk
  have hneg := neg_lt_zero.mpr (half_pos ha)
  have hm : -(a/2) * ‖v‖^2 < ⟪v,f.J 0 v⟫_ℝ := by
    rw [hk',inner_zero_right]
    exact mul_neg_of_neg_of_pos hneg (sq_pos_of_pos (norm_pos_iff.mpr hv))
  obtain ⟨c,hc,R,hR,⟨u,hu⟩,r,hr,hg⟩ := exists_shift_gap
    (continuous_iff_continuousAt.mpr fun z => (f.dJ z).continuousAt) (f.symm 0)
    (show -a < -(a/2) by linarith) ⟨v,hm⟩
  have hn := shift_basin_null μ (convex_ball _ _) (fun z _ => f.dF z) hR hu c hg 0
  refine ⟨-c,_,neg_lt.mp hc.1,hn,?_⟩
  intro x hx l hl hh
  have ht := hx.1.eventually (Metric.ball_mem_nhds (0:E) hr)
  obtain ⟨N,hN⟩ := integer_tail f.law (x := x) (P := fun y => y ∈ Metric.ball 0 r) ht
  refine ⟨N,fun t => f.φ t (f.φ (N:ℝ) x), f.init _, ?_,fun t h => ⟨hN t h, f.ode _ _ h⟩⟩
  simpa only [sub_zero] using f.shifted_fast x hl hh N

theorem fast_basin_null (hp : NullPullbacks μ f.φ) (hk : ∃ u : E, u ≠ 0 ∧ f.J 0 u = 0) :
    μ f.Fast = 0 := by
  choose b T hb hn ha using (fun a : Ioi (0:ℝ) => f.fast_trap μ hk a a.property)
  refine tail_cover_null μ f.φ hp (Ioi (0:ℝ)) (fun a => Ioi (b a)) (fun _ => isOpen_Ioi)
    (fun a h => mem_iUnion.mpr ⟨⟨a,h⟩,hb ⟨a,h⟩⟩) T hn ?_
  intro x hx
  obtain ⟨l,hl,hh⟩ := hx.2
  exact ⟨l,hl,fun i hi => ha i x hx l hi hh⟩

#print axioms unstable_basin_null
#print axioms fast_basin_null
end Dynamics.ChartFlow
