import KernelBasin

/-!
# Recentering a chart flow

Translation preserves the differential identities, the forward flow law
and the pullback of null sets. In particular, translating by a candidate
endpoint identifies its full basin with the zero basin of the shifted
flow, without any measurability assumption on those basins.
-/

noncomputable section
open Set Filter Topology MeasureTheory
namespace Dynamics.ChartFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
private theorem add_sub_shift (p x : E) : p + (x - p) = x := by
  rw [add_comm, sub_add_cancel]

/-- The original coordinate x = p + y is replaced by y. -/
def atPoint (f : ChartFlow E) (p : E) : ChartFlow E where
  φ t x := f.φ t (p + x) - p
  F x := f.F (p + x)
  J x := f.J (p + x)
  H x := f.H (p + x)
  init x := by rw [f.init, add_comm, add_sub_cancel_right]
  law := by
    intro s t hs ht x
    dsimp only
    rw [add_sub_shift, f.law s t hs ht]
  ode x t ht := by
    rw [add_sub_shift]
    exact (f.ode (p + x) t ht).sub_const p
  dF z := by
    have h : HasFDerivAt (fun y : E => p + y) (ContinuousLinearMap.id ℝ E) z :=
      (hasFDerivAt_id (𝕜 := ℝ) z).const_add p
    exact (f.dF (p + z)).comp z h
  dJ z := by
    have h : HasFDerivAt (fun y : E => p + y) (ContinuousLinearMap.id ℝ E) z :=
      (hasFDerivAt_id (𝕜 := ℝ) z).const_add p
    exact (f.dJ (p + z)).comp z h
  cont := f.cont.comp (continuous_const.add continuous_id)
  symm z := f.symm (p + z)
  symmH z := f.symmH (p + z)

@[simp] theorem atPoint_φ (f : ChartFlow E) (p : E) (t : ℝ) (x : E) :
    (f.atPoint p).φ t x = f.φ t (p+x) - p := rfl

@[simp] theorem atPoint_F (f : ChartFlow E) (p x : E) :
    (f.atPoint p).F x = f.F (p+x) := rfl

@[simp] theorem atPoint_J (f : ChartFlow E) (p x : E) :
    (f.atPoint p).J x = f.J (p+x) := rfl

@[simp] theorem atPoint_H (f : ChartFlow E) (p x : E) :
    (f.atPoint p).H x = f.H (p+x) := rfl

variable [MeasurableSpace E] [BorelSpace E]

theorem nullPullbacks_atPoint (f : ChartFlow E) (μ : Measure E)
    [μ.IsAddLeftInvariant] (p : E) (hp : NullPullbacks μ f.φ) :
    NullPullbacks μ (f.atPoint p).φ := by
  intro N A hA
  have hA' : μ ((fun x => -p + x) ⁻¹' A) = 0 :=
    (measure_preimage_add μ (-p) A).trans hA
  have ht := hp N _ hA'
  have he : (f.atPoint p).φ (N : ℝ) ⁻¹' A =
      (fun x => p+x) ⁻¹' (f.φ (N : ℝ) ⁻¹' ((fun x => -p+x) ⁻¹' A)) := by
    ext x
    simp only [mem_preimage, atPoint_φ, sub_eq_add_neg, add_comm (-p)]
  rw [he, measure_preimage_add]
  exact ht

/-- An exact equality, valid for outer measures of nonmeasurable basins. -/
theorem measure_basin_atPoint (f : ChartFlow E) (μ : Measure E)
    [μ.IsAddLeftInvariant] (p : E) :
    μ {x | Tendsto (fun t => (f.atPoint p).φ t x) atTop (𝓝 0)} =
      μ {x | Tendsto (fun t => f.φ t x) atTop (𝓝 p)} := by
  let A := {x | Tendsto (fun t => f.φ t x) atTop (𝓝 p)}
  have h : {x | Tendsto (fun t => (f.atPoint p).φ t x) atTop (𝓝 0)} =
      (fun x => p+x) ⁻¹' A := by
    ext x
    change Tendsto (fun t => f.φ t (p + x) - p) atTop (𝓝 0) ↔
      Tendsto (fun t => f.φ t (p + x)) atTop (𝓝 p)
    exact tendsto_sub_nhds_zero_iff
  rw [h, measure_preimage_add]

theorem null_atPoint (f : ChartFlow E) (μ : Measure E)
    [μ.IsAddLeftInvariant] (p : E)
    (h : μ {x | Tendsto (fun t => (f.atPoint p).φ t x) atTop (𝓝 0)} = 0) :
    μ {x | Tendsto (fun t => f.φ t x) atTop (𝓝 p)} = 0 :=
  (f.measure_basin_atPoint μ p).symm.trans h

#print axioms atPoint
#print axioms nullPullbacks_atPoint
#print axioms null_atPoint

end Dynamics.ChartFlow
