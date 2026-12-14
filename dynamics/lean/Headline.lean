import AnalyticFlow
import FlatFinish
import SevenBasin

open Set KuramotoCore.S7Explicit
namespace Dynamics.Quarter

/-- Exactly the closed ray starting at the algebraic value from the static proof. -/
theorem universalDynamics_iff_mu0_le (hL : Cited.Lojasiewicz) (hK : Cited.LimitingSecants)
    (τ : ℝ) : UniversalDynamics τ ↔ mu0 ≤ τ := by
  constructor
  · intro hu
    exact le_of_not_gt (fun h => not_universalDynamics_lt_mu0 h hu)
  · intro ht n hn G hd
    have hm : (1:ℝ)/2 < mu0 := by linarith only [mu0_bounds.1]
    have hm' : mu0 ≤ 1 := by linarith only [mu0_bounds.2]
    obtain ⟨hc,hb⟩ := density_bridge hn hm hm' (ht.trans hd)
    exact graph_sync hL hK (by omega) hc (flatTransfer_mu0 n hn G hb)

/-- The infimum is attained. The only parameters are the two cited general
analytic results. The two graph theorems have no such parameters. -/
theorem exact_dynamic_threshold (hL : Cited.Lojasiewicz) (hK : Cited.LimitingSecants) :
    dynamicalThreshold = KuramotoCore.S7Explicit.mu0 ∧
      UniversalDynamics KuramotoCore.S7Explicit.mu0 := by
  have ht := universalDynamics_iff_mu0_le hL hK
  have he : {τ | UniversalDynamics τ} = Ici mu0 := Set.ext (fun τ => ht τ)
  exact ⟨by rw [dynamicalThreshold,he,csInf_Ici], (ht mu0).mpr le_rfl⟩

#check exact_dynamic_threshold
#print axioms lowerFamily_mu0
#print axioms nonsync_open_basin_mu0
#print axioms flatTransfer_mu0
#print axioms universalDynamics_iff_mu0_le
#print axioms exact_dynamic_threshold
end Dynamics.Quarter
