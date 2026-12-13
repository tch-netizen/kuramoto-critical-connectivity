import CriticalThreshold
import SoftLift

namespace KuramotoCore

/-- Doubling every vertex into a clique strictly increases noncomplete connectivity. -/
theorem connectivity_double_clique_gt {n : ℕ} (hn : 2 ≤ n) (G : Graph n)
    (hG : connectivity G < 1) :
    connectivity G < connectivity (CliqueBlowup.graph G (m:=2)) := by
  classical
  letI : NeZero (n*2) := ⟨by omega⟩
  have hd : 2*minimumDegree G+1 ≤ minimumDegree (CliqueBlowup.graph G (m:=2)) := by
    have hmin : minimumDegree (CliqueBlowup.graph G (m:=2)) =
        (CliqueBlowup.graph G (m:=2)).minDegree := by
      unfold minimumDegree
      congr 1
    rw [hmin]
    apply (CliqueBlowup.graph G (m:=2)).le_minDegree_of_forall_le_degree
    intro i
    rw [CliqueBlowup.graph_degree]
    have hi : minimumDegree G ≤ G.degree (CliqueBlowup.labels.symm i).1 :=
      G.minDegree_le_degree _
    omega
  have hdR : 2*(minimumDegree G:ℝ)+1 ≤
      (minimumDegree (CliqueBlowup.graph G (m:=2)):ℝ) := by exact_mod_cast hd
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hden : (0:ℝ) < (n:ℝ)-1 := by linarith
  have hden2 : (0:ℝ) < (n:ℝ)*2-1 := by linarith
  have hcast : ((n-1:ℕ):ℝ) = (n:ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
  have hcast2 : ((n*2-1:ℕ):ℝ) = (n:ℝ)*2-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n*2)]; norm_num
  have hbelow : (minimumDegree G:ℝ) < (n:ℝ)-1 := by
    have hh : (minimumDegree G:ℝ)/((n:ℝ)-1)<1 := by
      simpa only [connectivity,hcast] using hG
    exact (div_lt_one hden).mp hh
  rw [connectivity,connectivity,hcast,hcast2]
  apply (div_lt_div_iff₀ hden hden2).mpr
  have hmul := mul_le_mul_of_nonneg_right hdR hden.le
  nlinarith

/-- The infimum threshold is attained for the original all-finite-graph statement.
A hypothetical counterexample at the endpoint could be clique-doubled to one
strictly above it, contradicting the defining infimum property. -/
theorem universalSynchronization_at_critical : UniversalSynchronization criticalConnectivity := by
  classical
  intro n hn G hG θ hlocal
  by_contra hns
  have hbelow : connectivity G < 1 := by
    by_contra hh
    exact hns (universalSynchronization_three_quarters n hn G
      ((show (3/4:ℝ) ≤ 1 by norm_num).trans (le_of_not_gt hh)) θ hlocal)
  have hraise := connectivity_double_clique_gt hn G hbelow
  have hstrict : criticalConnectivity < connectivity (CliqueBlowup.graph G (m:=2)) :=
    hG.trans_lt hraise
  have hU := universalSynchronization_above_critical hstrict
  have hmin := CliqueBlowup.phase_isLocalMinimum G θ (by norm_num : 0 < 2) hlocal
  have hnot := CliqueBlowup.phase_notSynchronous θ (by norm_num : 0 < 2) hns
  exact hnot (hU (n*2) (by omega) (CliqueBlowup.graph G) le_rfl (CliqueBlowup.phase θ) hmin)

theorem universalSynchronization_iff_critical_le (τ : ℝ) :
    UniversalSynchronization τ ↔ criticalConnectivity ≤ τ := by
  constructor
  · exact fun h => csInf_le synchronization_thresholds_bddBelow h
  · exact fun h => universalSynchronization_mono h universalSynchronization_at_critical

theorem nonsynchronousLocalMinimumExists_iff_lt_critical (τ : ℝ) :
    NonsynchronousLocalMinimumExists τ ↔ τ < criticalConnectivity := by
  rw [nonsynchronousLocalMinimumExists_iff_not_universal,
    universalSynchronization_iff_critical_le,not_le]

theorem criticalConnectivity_isLeast :
    IsLeast {τ : ℝ | UniversalSynchronization τ} criticalConnectivity :=
  ⟨universalSynchronization_at_critical,
    fun τ hτ => (universalSynchronization_iff_critical_le τ).mp hτ⟩

#print axioms connectivity_double_clique_gt
#print axioms universalSynchronization_at_critical
#print axioms universalSynchronization_iff_critical_le
#print axioms nonsynchronousLocalMinimumExists_iff_lt_critical
#print axioms criticalConnectivity_isLeast

end KuramotoCore
