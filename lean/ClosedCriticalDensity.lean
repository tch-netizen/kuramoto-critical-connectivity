import ThresholdAttainment
import S7AlgebraicLower
import EndpointArithmetic

namespace KuramotoCore.Round12

/-- A fixed counterexample constrains the threshold by its density after
    counting each vertex as its own neighbor. The lift is valid even for
    a degenerate local minimum. -/
theorem closed_density_le_critical {n : ℕ} (hn : 2≤n) (G : Graph n)
    {θ : Phase n} (h : IsLocalMinimum G θ) (hns : ¬Synchronous θ) :
    (minimumDegree G:ℝ)+1≤criticalConnectivity*(n:ℝ) := by
  classical
  by_contra! hgap
  have hδ : 0<(minimumDegree G:ℝ)+1-criticalConnectivity*(n:ℝ) := sub_pos.mpr hgap
  obtain ⟨m,hm⟩ := exists_nat_gt (1/((minimumDegree G:ℝ)+1-criticalConnectivity*(n:ℝ)))
  have hmp : 0 < m := by exact_mod_cast (div_pos zero_lt_one hδ).trans hm
  have hmul : 2≤n*m := by simpa using Nat.mul_le_mul hn (show 1 ≤ m from hmp)
  haveI : NeZero (n*m) := ⟨by omega⟩
  have hd : (minimumDegree G+1)*m-1 ≤ minimumDegree (CliqueBlowup.graph G (m:=m)) := by
    have hmin : minimumDegree (CliqueBlowup.graph G (m:=m)) =
        (CliqueBlowup.graph G (m:=m)).minDegree := by
      unfold minimumDegree
      congr 1
    rw [hmin]
    apply (CliqueBlowup.graph G (m:=m)).le_minDegree_of_forall_le_degree
    intro i
    rw [CliqueBlowup.graph_degree]
    have hi : minimumDegree G ≤ G.degree (CliqueBlowup.labels.symm i).1 :=
      G.minDegree_le_degree _
    exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right hi 1)) _
  have hd' : ((minimumDegree G:ℝ)+1)*(m:ℝ) ≤
      (minimumDegree (CliqueBlowup.graph G (m:=m)):ℝ)+1 := by
    exact_mod_cast (show (minimumDegree G+1)*m ≤
      minimumDegree (CliqueBlowup.graph G (m:=m))+1 by omega)
  have hl : 0<criticalConnectivity :=
    lt_of_lt_of_le (by norm_num) S7Analytic.criticalConnectivity_lower_decimal.le
  have hc : criticalConnectivity≤connectivity (CliqueBlowup.graph G (m:=m)) := by
    have hp : (0:ℝ)<((n*m-1:ℕ):ℝ) := by exact_mod_cast (show 0<n*m-1 by omega)
    apply (le_div_iff₀ hp).mpr
    rw [Nat.cast_sub (by omega : 1≤n*m),Nat.cast_mul,Nat.cast_one]
    linarith only [hd',hl,(div_lt_iff₀ hδ).mp hm]
  exact CliqueBlowup.phase_notSynchronous θ hmp hns
    (universalSynchronization_at_critical (n*m) hmul _ hc _
      (CliqueBlowup.phase_isLocalMinimum G θ hmp h))

theorem closed_density_ne_mu0 {n : ℕ} (hn : 0<n) (G : Graph n) :
    S7Explicit.mu0*(n:ℝ) ≠ (minimumDegree G:ℝ)+1 := by
  simpa only [Nat.cast_add,Nat.cast_one] using
    S7Explicit.endpoint_no_natural_ratio n hn (minimumDegree G+1)

theorem closed_endpoint_iff :
    criticalConnectivity=S7Explicit.mu0 ↔
      ∀n : ℕ, 2≤n → ∀G : Graph n, S7Explicit.mu0*(n:ℝ)<(minimumDegree G:ℝ)+1 →
        ∀θ : Phase n, IsLocalMinimum G θ → Synchronous θ := by
  constructor
  · intro he n hn G hd θ h
    by_contra hns
    have hu := closed_density_le_critical hn G h hns
    rw [he] at hu
    exact (not_lt_of_ge hu) hd
  · intro H
    refine le_antisymm ((universalSynchronization_iff_critical_le _).mp ?_)
      S7Analytic.mu0_le_criticalConnectivity
    intro n hn G hd θ h
    have hp : (0:ℝ)<((n-1:ℕ):ℝ) := by exact_mod_cast (show 0<n-1 by omega)
    have hm := (le_div_iff₀ hp).mp hd
    rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one] at hm
    exact H n hn G (by linarith only [hm,S7Explicit.mu0_bounds.2]) θ h

end KuramotoCore.Round12

#print axioms KuramotoCore.Round12.closed_density_le_critical
#print axioms KuramotoCore.Round12.closed_density_ne_mu0
#print axioms KuramotoCore.Round12.closed_endpoint_iff
