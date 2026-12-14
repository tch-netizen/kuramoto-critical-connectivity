import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Nullity by a forbidden direction

The two-orbit comparison excludes a direction from every nonzero
difference of points in a trapped set. We use a closed condition on
differences to avoid imposing measurability on this set.
-/

open MeasureTheory Set

namespace Dynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Each translate of a line meets the set at most once. Tonelli's theorem
on the translation parameters gives nullity for the ambient measure. -/
theorem null_of_transversal (μ : Measure E) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {s : Set E} (hs : MeasurableSet s) (e : E)
    (h : ∀ x ∈ s, ∀ y ∈ s, ∀ t : ℝ, x - y = t • e → t = 0) : μ s = 0 := by
  have hm : MeasurableSet {p : ℝ × E | p.1 • e + p.2 ∉ s} := by
    exact (hs.preimage ((continuous_fst.smul continuous_const).add continuous_snd).measurable).compl
  have hae : ∀ᵐ t : ℝ ∂volume, ∀ᵐ x ∂μ, t • e + x ∉ s := by
    apply (Measure.ae_ae_comm (p := fun (t : ℝ) x => t • e + x ∉ s) hm).mpr
    refine ae_of_all _ fun x => ?_
    have hsub : Set.Subsingleton {t : ℝ | t • e + x ∈ s} := by
      intro t ht u hu
      apply sub_eq_zero.mp
      apply h _ ht _ hu
      rw [add_sub_add_right_eq_sub, sub_smul]
    simpa only [ae_iff, not_not] using hsub.measure_zero volume
  obtain ⟨t, ht⟩ := hae.exists
  rw [← measure_preimage_add μ (t • e) s]
  simpa only [ae_iff, not_not] using ht

/-- A pairwise closed constraint on differences which excludes every
nonzero multiple of a fixed vector forces outer measure zero. -/
theorem cone_null (μ : Measure E) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {s : Set E} {P : E → Prop} (e : E)
    (hclosed : IsClosed {d | P d})
    (hd : ∀ x ∈ s, ∀ y ∈ s, P (x - y))
    (he : ∀ t : ℝ, P (t • e) → t = 0) : μ s = 0 := by
  have h₁ (x : E) (hx : x ∈ s) : closure s ⊆ {y | P (x - y)} :=
    closure_minimal (fun y hy => hd x hx y hy)
      (hclosed.preimage (continuous_const.sub continuous_id))
  have h₂ (y : E) (hy : y ∈ closure s) : closure s ⊆ {x | P (x - y)} :=
    closure_minimal (fun x hx => h₁ x hx hy)
      (hclosed.preimage (continuous_id.sub continuous_const))
  refine measure_mono_null subset_closure
    (null_of_transversal μ isClosed_closure.measurableSet e ?_)
  intro x hx y hy t ht
  apply he t
  rw [← ht]
  exact h₂ y hy hx

#print axioms null_of_transversal
#print axioms cone_null

end Dynamics
