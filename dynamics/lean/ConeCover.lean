import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Topology.Bases

/-!
# Countable reduction for tails of convergent trajectories

Even if every limiting direction needs its own estimates, second
countability and integer-time pullbacks suffice. No measurability is
assumed of the set of endpoints, of the flow, or of the trapped sets.
The hypotheses explicitly require preservation of nullity by pullback.
-/

open MeasureTheory Set Filter Topology

namespace Dynamics

section General

variable {E : Type*} {ι : Type*}

def NullPullbacks [MeasurableSpace E] (μ : Measure E) (F : ℝ → E → E) : Prop :=
  ∀ (N : ℕ) (A : Set E), μ A = 0 → μ (F (N : ℝ) ⁻¹' A) = 0

def ForwardLaw (F : ℝ → E → E) : Prop :=
  ∀ (s t : ℝ), 0 ≤ s → 0 ≤ t → ∀ x : E, F s (F t x) = F (s+t) x

/-- One index for a limiting point, one integer for the beginning
of the tail. The index space may have arbitrary cardinality. -/
theorem tail_cover_null [MeasurableSpace E] {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X]
    (μ : Measure E) (F : ℝ → E → E) (hpull : NullPullbacks μ F)
    (S : Set X) (C : ι → Set X) (ho : ∀ i, IsOpen (C i))
    (hc : S ⊆ ⋃ i, C i) (T : ι → Set E) (hn : ∀ i, μ (T i) = 0)
    {B : Set E} (hB : ∀ x ∈ B, ∃ e ∈ S, ∀ i, e ∈ C i →
      ∃ N : ℕ, F (N : ℝ) x ∈ T i) : μ B = 0 := by
  obtain ⟨I, hI, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable C ho
  have hnull : μ (⋃ i ∈ I, ⋃ N : ℕ, F (N : ℝ) ⁻¹' T i) = 0 := by
    apply (measure_biUnion_null_iff hI).mpr
    intro i _
    exact measure_iUnion_null fun N => hpull N (T i) (hn i)
  refine measure_mono_null ?_ hnull
  intro x hx
  obtain ⟨e, he, htail⟩ := hB x hx
  obtain ⟨i, hi, hei⟩ := mem_iUnion₂.mp
    (show e ∈ ⋃ i ∈ I, C i by rw [hcover]; exact hc he)
  obtain ⟨N, hN⟩ := htail i hei
  exact mem_iUnion₂.mpr ⟨i, hi, mem_iUnion.mpr ⟨N, hN⟩⟩

/-- Turn any eventual pointwise condition into a single translated orbit
on which the condition holds for all nonnegative times. -/
theorem integer_tail {F : ℝ → E → E} (hF : ForwardLaw F)
    {x : E} {P : E → Prop} (h : ∀ᶠ t in atTop, P (F t x)) :
    ∃ N : ℕ, ∀ t : ℝ, 0 ≤ t → P (F t (F (N : ℝ) x)) := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 h
  obtain ⟨N, hN⟩ := exists_nat_ge a
  refine ⟨N, fun t ht => ?_⟩
  rw [hF t N ht (Nat.cast_nonneg _) x]
  exact ha _ (hN.trans (le_add_of_nonneg_left ht))

/-- Ordinary critical points may form an uncountable set. No sum over
individual basins is used. -/
theorem endpoint_cover_null [MeasurableSpace E] [TopologicalSpace E]
    [SecondCountableTopology E]
    (μ : Measure E) (F : ℝ → E → E) (hF : ForwardLaw F) (hpull : NullPullbacks μ F)
    (S : Set E) (C : ι → Set E) (ho : ∀ i, IsOpen (C i))
    (hc : S ⊆ ⋃ i, C i)
    (hn : ∀ i, μ {x | ∀ t : ℝ, 0 ≤ t → F t x ∈ C i} = 0) :
    μ {x | ∃ p ∈ S, Tendsto (fun t => F t x) atTop (𝓝 p)} = 0 := by
  apply tail_cover_null μ F hpull S C ho hc
    (fun i => {x | ∀ t : ℝ, 0 ≤ t → F t x ∈ C i}) hn
  rintro x ⟨p, hp, hx⟩
  refine ⟨p, hp, fun i hi => ?_⟩
  exact integer_tail hF (x := x) (P := fun y => y ∈ C i) (hx.eventually ((ho i).mem_nhds hi))

end General

section Secants

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def secantDir (z : E) := ‖z‖⁻¹ • z

def secantTrapped (F : ℝ → E → E) (C : Set E) (δ : ℝ) : Set E :=
  {x | Tendsto (fun t => F t x) atTop (𝓝 0) ∧
    ∀ t : ℝ, 0 ≤ t → 0 < ‖F t x‖ ∧ ‖F t x‖ < δ ∧ secantDir (F t x) ∈ C}

def secantBasin (F : ℝ → E → E) (S : Set E) : Set E :=
  {x | Tendsto (fun t => F t x) atTop (𝓝 0) ∧
    ∃ e ∈ S, Tendsto (fun t => secantDir (F t x)) atTop (𝓝 e)}

omit [NormedSpace ℝ E] in
theorem tendsto_forward_shift {F : ℝ → E → E} (hF : ForwardLaw F)
    {x p : E} (hx : Tendsto (fun t => F t x) atTop (𝓝 p))
    (u : ℝ) (hu : 0 ≤ u) :
    Tendsto (fun t => F t (F u x)) atTop (𝓝 p) := by
  have ht : Tendsto (fun t : ℝ => t+u) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right hu) tendsto_id
  apply (hx.comp ht).congr'
  exact (eventually_ge_atTop (0 : ℝ)).mono fun t h => (hF t u h hu x).symm

/-- A nonzero limiting secant direction in an open cap places the
entire tail in that cap, with any prescribed positive radius. -/
theorem secant_integer_tail {F : ℝ → E → E} (hF : ForwardLaw F)
    {x e : E} (hx : Tendsto (fun t => F t x) atTop (𝓝 0))
    (he : e ≠ 0) (hd : Tendsto (fun t => secantDir (F t x)) atTop (𝓝 e))
    {C : Set E} (ho : IsOpen C) (heC : e ∈ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, F (N : ℝ) x ∈ secantTrapped F C δ := by
  have hsmall : ∀ᶠ t in atTop, ‖F t x‖ < δ :=
    hx.norm.eventually (gt_mem_nhds (by simpa using hδ))
  have hnonzero : ∀ᶠ t in atTop, secantDir (F t x) ≠ 0 :=
    hd.eventually (isOpen_ne.mem_nhds he)
  have hcap : ∀ᶠ t in atTop, secantDir (F t x) ∈ C := hd.eventually (ho.mem_nhds heC)
  have htail : ∀ᶠ t in atTop, 0 < ‖F t x‖ ∧ ‖F t x‖ < δ ∧ secantDir (F t x) ∈ C := by
    filter_upwards [hnonzero, hsmall, hcap] with t ht h₁ h₂
    refine ⟨norm_pos_iff.mpr ?_, h₁, h₂⟩
    intro hz
    apply ht
    simp [hz, secantDir]
  obtain ⟨N, hN⟩ := integer_tail hF (x := x)
    (P := fun y => 0 < ‖y‖ ∧ ‖y‖ < δ ∧ secantDir y ∈ C) htail
  exact ⟨N, tendsto_forward_shift hF hx N (Nat.cast_nonneg _), hN⟩

/-- The direction set need not be compact, closed, or measurable.
The radii and the local nullity arguments need not be uniform. -/
theorem secant_cover_null [MeasurableSpace E] [SecondCountableTopology E] {ι : Type*}
    (μ : Measure E) (F : ℝ → E → E) (hF : ForwardLaw F) (hpull : NullPullbacks μ F)
    (S : Set E) (hs : 0 ∉ S) (C : ι → Set E) (ho : ∀ i, IsOpen (C i))
    (hc : S ⊆ ⋃ i, C i) (δ : ι → ℝ) (hδ : ∀ i, 0 < δ i)
    (hn : ∀ i, μ (secantTrapped F (C i) (δ i)) = 0) :
    μ (secantBasin F S) = 0 := by
  apply tail_cover_null μ F hpull S C ho hc (fun i => secantTrapped F (C i) (δ i)) hn
  rintro x ⟨hx, e, he, hd⟩
  have hne : e ≠ 0 := fun h => hs (h ▸ he)
  exact ⟨e, he, fun i hi => secant_integer_tail hF hx hne hd (ho i) hi (hδ i)⟩

end Secants

#print axioms tail_cover_null
#print axioms endpoint_cover_null
#print axioms secant_integer_tail
#print axioms secant_cover_null

end Dynamics
