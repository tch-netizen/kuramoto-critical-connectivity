import Circulant16Minimum
import StrictLift

namespace KuramotoCore.Circulant16Family

abbrev graph (m : ℕ) : Graph (160*m) := CliqueBlowup.graph Circulant16.graph
noncomputable def phase (m : ℕ) : Phase (160*m) := CliqueBlowup.phase Circulant16.phase

theorem phase_isLocalMinimum {m : ℕ} (hm : 0 < m) :
    IsLocalMinimum (graph m) (phase m) := by
  exact CliqueBlowup.phase_isLocalMinimum_of_strict_gap Circulant16.graph
    Circulant16.phase hm (Circulant16.labels (0,0)) (1/10000) (by norm_num)
    Circulant16.phase_isLocalMinimum Circulant16.graph_grounded_hessian_gap

theorem phase_notSynchronous {m : ℕ} (hm : 0 < m) : ¬ Synchronous (phase m) :=
  CliqueBlowup.phase_notSynchronous Circulant16.phase hm Circulant16.phase_notSynchronous

theorem graph_connectivity {m : ℕ} (hm : 0 < m) :
    connectivity (graph m) = (108*(m:ℝ)-1)/(160*(m:ℝ)-1) := by
  have hh := CliqueBlowup.graph_connectivity_regular Circulant16.graph
    (by norm_num : 0 < 160) hm 107 Circulant16.graph_degree
  norm_num at hh
  exact hh

theorem exists_size_ratio {τ : ℝ} (hτ : τ < 27/40) :
    ∃ m : ℕ, 0 < m ∧ τ ≤ (108*(m:ℝ)-1)/(160*(m:ℝ)-1) := by
  have hd : 0 < 108-160*τ := by linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (max ((1-τ)/(108-160*τ)) 1)
  have hm1 : (1:ℝ) < m := lt_of_le_of_lt (le_max_right _ _) hm
  have hmNat : 0 < m := by exact_mod_cast (lt_trans (by norm_num : (0:ℝ)<1) hm1)
  have hmq : (1-τ)/(108-160*τ) < (m:ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
  have hmul : 1-τ < (m:ℝ)*(108-160*τ) := (div_lt_iff₀ hd).mp hmq
  refine ⟨m,hmNat,?_⟩
  apply (le_div_iff₀ (show 0 < 160*(m:ℝ)-1 by linarith)).2
  nlinarith

/-- Actual finite simple-graph witnesses at every threshold strictly below27/40. -/
theorem nonsynchronousLocalMinimumExists_lt_27_40 {τ : ℝ} (hτ : τ < 27/40) :
    NonsynchronousLocalMinimumExists τ := by
  obtain ⟨m,hm,hratio⟩ := exists_size_ratio hτ
  refine ⟨160*m,by omega,graph m,?_,phase m,phase_isLocalMinimum hm,phase_notSynchronous hm⟩
  rw [graph_connectivity hm]
  exact hratio

#print axioms phase_isLocalMinimum
#print axioms graph_connectivity
#print axioms nonsynchronousLocalMinimumExists_lt_27_40
#print axioms CliqueBlowup.phase_isLocalMinimum_of_strict_gap

end KuramotoCore.Circulant16Family
