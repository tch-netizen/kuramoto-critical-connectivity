import Headline

open KuramotoCore.S7Explicit
namespace Dynamics.Quarter

/-- A finite-order strengthening at the closed degree floor. -/
theorem globalSync_of_closed_degree_mu0 (hL : Cited.Lojasiewicz) (hK : Cited.LimitingSecants)
    {n : ℕ} (hn : 2 ≤ n) {G : Graph n} (hb : mu0 * (n : ℝ) ≤ (delta G : ℝ) + 1) :
    GlobalSync G := by
  have hm : (1:ℝ)/2 < mu0 := by linarith only [mu0_bounds.1]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ht : (n : ℝ) < 2 * ((delta G : ℝ) + 1) := by
    linarith only [mul_lt_mul_of_pos_right hm hn', hb]
  exact graph_sync hL hK (by omega)
    (connected_of_closed_degree (by omega) (by exact_mod_cast ht))
    (flatTransfer_mu0 n hn G hb)

theorem dynamicalThreshold_eq_static (hL : Cited.Lojasiewicz) (hK : Cited.LimitingSecants) :
    dynamicalThreshold = KuramotoCore.criticalConnectivity :=
  (exact_dynamic_threshold hL hK).1.trans criticalConnectivity_eq.symm

#print axioms globalSync_of_closed_degree_mu0
#print axioms dynamicalThreshold_eq_static
end Dynamics.Quarter
