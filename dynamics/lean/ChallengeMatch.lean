import DynamicalChallenge
import SevenLower

/-! Kernel checks that the standalone statement and each of its principal
components reduce to the definitions used in the proofs. -/
open MeasureTheory
namespace Dynamics.Challenge

variable {n : ℕ}

theorem graph_match : Graph n = Quarter.Graph n := rfl
theorem phase_match : Phase n = Quarter.Phase n := rfl
theorem volume_match : (volume : Measure (Phase n)) =
    (volume : Measure (Quarter.Phase n)) := rfl
theorem delta_match : @delta = @Quarter.delta := rfl
theorem density_match : @density = @Quarter.density := rfl
theorem torque_match : @torque = @Quarter.torque := rfl
theorem solves_match : @Solves = @Quarter.Solves := rfl
theorem sync_match : @Sync = @Quarter.Sync := rfl
theorem globalSync_match : @GlobalSync = @Quarter.GlobalSync := rfl
theorem universalDynamics_match : UniversalDynamics = Quarter.UniversalDynamics := rfl
theorem dynamicalThreshold_match : dynamicalThreshold = Quarter.dynamicalThreshold := rfl
theorem polynomial_match : polynomial = KuramotoCore.S7Algebra.polynomial := rfl
theorem canonicalQ_match : canonicalQ = KuramotoCore.S7Explicit.canonicalQ := rfl
theorem mu0_match : mu0 = KuramotoCore.S7Explicit.mu0 := rfl

theorem statement_match : Statement = (Cited.Lojasiewicz → Cited.LimitingSecants →
    Quarter.dynamicalThreshold = KuramotoCore.S7Explicit.mu0 ∧
    Quarter.UniversalDynamics KuramotoCore.S7Explicit.mu0) := rfl

#print axioms statement_match
end Dynamics.Challenge
