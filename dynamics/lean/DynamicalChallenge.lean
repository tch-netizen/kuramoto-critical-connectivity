import Mathlib
import CitedTheorems

/-! The dynamical threshold in the original phase coordinates.
The only external hypotheses are the two general analytic statements below. -/
noncomputable section
open Filter Topology MeasureTheory
namespace Dynamics.Challenge

abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
abbrev Phase (n : ℕ) := Fin n → ℝ
variable {n : ℕ}

def delta (G : Graph n) : ℕ := by classical exact G.minDegree
def density (G : Graph n) : ℝ := (delta G : ℝ) / ((n - 1 : ℕ) : ℝ)

def torque (G : Graph n) (θ : Phase n) : Phase n := by
  classical
  exact fun i => ∑ j, if G.Adj i j then Real.sin (θ j - θ i) else 0

def Solves (G : Graph n) (θ : Phase n) (X : ℝ → Phase n) : Prop :=
  X 0 = θ ∧ ∀ t : ℝ, 0 ≤ t → HasDerivAt X (torque G (X t)) t

def Sync (θ : Phase n) : Prop := ∀ i j, Real.cos (θ i - θ j) = 1

/-- Volume is Lebesgue measure on all of ℝⁿ. In the proof, subtracting the
mean gives the zero-sum component in H n. Together with the conserved mean
this is an invertible linear change of coordinates. A Haar-null exceptional
set in H n times ℝ is null, and common shifts preserve the ODE and synchrony. -/
def GlobalSync (G : Graph n) : Prop :=
  ∀ᵐ θ ∂(volume : Measure (Phase n)), (∃ X, Solves G θ X) ∧
    ∃ p : Phase n, Sync p ∧ ∀ X, Solves G θ X → Tendsto X atTop (𝓝 p)

def UniversalDynamics (τ : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ G : Graph n, τ ≤ density G → GlobalSync G
def dynamicalThreshold : ℝ := sInf {τ | UniversalDynamics τ}

def polynomial (q : ℝ) : ℝ :=
  9*q^8 + 72*q^7 + 288*q^6 + 448*q^5 + 470*q^4 + 88*q^3 - 208*q^2 - 128*q - 15
def canonicalQ : ℝ := sSup {q : ℝ | 0 ≤ q ∧ q ≤ 1 ∧ polynomial q ≤ 0}
def mu0 : ℝ := (4 + 2*canonicalQ) / (7 + canonicalQ)

def Statement : Prop := Cited.Lojasiewicz → Cited.LimitingSecants →
  dynamicalThreshold = mu0 ∧ UniversalDynamics mu0

end Dynamics.Challenge
