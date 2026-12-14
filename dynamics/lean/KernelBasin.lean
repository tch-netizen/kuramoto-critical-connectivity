import ConeGap
import CapGeometry
import Reflector

/-! A measure-zero theorem for the entire family of trajectories approaching
the origin along *any* direction in the kernel. No isolatedness assumption.
The existence of a limiting direction is not used to prove this theorem.
It enters later when accounting for the whole basin. -/

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace Dynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A flow, in ordinary Euclidean coordinates, together with its derivatives.
The sign convention is F = -grad V, J = -Hess V. -/
structure ChartFlow (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  φ : ℝ → E → E
  F : E → E
  J : E → E →L[ℝ] E
  H : E → E →L[ℝ] E →L[ℝ] E
  init : ∀ x, φ 0 x = x
  law : ForwardLaw φ
  ode : ∀ x, ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s => φ s x) (F (φ t x)) t
  dF : ∀ z, HasFDerivAt F (J z) z
  dJ : ∀ z, HasFDerivAt J (H z) z
  cont : Continuous H
  symm : ∀ z x y, ⟪J z x,y⟫_ℝ = ⟪x,J z y⟫_ℝ
  symmH : ∀ z e x y, ⟪H z e x,y⟫_ℝ = ⟪x,H z e y⟫_ℝ

namespace ChartFlow

def KernelTest (f : ChartFlow E) : Prop :=
  ∀ e : E, ‖e‖ = 1 → f.J 0 e = 0 → ∃ u : E, f.J 0 u = 0 ∧ 0 < ⟪u,f.H 0 e u⟫_ℝ

def KernelDirs (f : ChartFlow E) := {e : E | ‖e‖ = 1 ∧ f.J 0 e = 0}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : ChartFlow E) (μ : Measure E) [SigmaFinite μ] [μ.IsAddLeftInvariant]

theorem kernel_cap_null (hA : ∀ x, ⟪x,f.J 0 x⟫_ℝ ≤ 0) (ht : f.KernelTest)
    (e : E) (he : e ∈ f.KernelDirs) :
    ∃ (C : Set E) (δ : ℝ), IsOpen C ∧ e ∈ C ∧ 0 < δ ∧
      μ (secantTrapped f.φ C δ) = 0 := by
  obtain ⟨R,hR,⟨u,hu⟩,weak,strict⟩ :=
    exists_reflector (f.J 0) (f.H 0 e) (f.symm _) (f.symmH _ _) hA (ht e he.1 he.2)
  obtain ⟨δ,hδ,hg⟩ := radial_gap f.dJ f.cont weak strict
  obtain ⟨C,ho,heC,s,cv,hs,hc⟩ := exists_convex_cap e he.1 hδ hδ
  refine ⟨C,δ,ho,heC,hδ,?_⟩
  have hn := local_basin_null μ cv (fun z _ => f.dF z) hR hu
    (fun z hz => hg z (hs z hz).1 (hs z hz).2.1 (hs z hz).2.2) 0
  refine measure_mono_null ?_ hn
  rintro x ⟨hx,ha⟩
  refine ⟨fun t => f.φ t x, f.init x, hx, ?_⟩
  intro t h
  obtain ⟨h₁,h₂,h₃⟩ := ha t h
  exact ⟨hc _ h₁ h₂ h₃, f.ode x t h⟩

theorem kernel_basin_null (hp : NullPullbacks μ f.φ)
    (hA : ∀ x, ⟪x,f.J 0 x⟫_ℝ ≤ 0) (ht : f.KernelTest) :
    μ (secantBasin f.φ f.KernelDirs) = 0 := by
  have h : ∀ e : f.KernelDirs, ∃ (C : Set E) (δ : ℝ), IsOpen C ∧ e.val ∈ C ∧
      0 < δ ∧ μ (secantTrapped f.φ C δ) = 0 :=
    fun e => f.kernel_cap_null μ hA ht e e.property
  choose C δ ho hc hd hn using h
  apply secant_cover_null μ f.φ f.law hp f.KernelDirs _ C ho _ δ hd hn
  · intro hz
    have hbad : ‖(0:E)‖ = 1 := hz.1
    simp at hbad
  · exact fun e he => mem_iUnion.mpr ⟨⟨e,he⟩,hc ⟨e,he⟩⟩

#print axioms kernel_basin_null

end ChartFlow
end Dynamics
