import ThreeQuarterSynchronization
import Circulant16Family

namespace KuramotoCore

theorem universalSynchronization_mono {a b : ℝ} (hab : a ≤ b)
    (ha : UniversalSynchronization a) : UniversalSynchronization b := by
  intro n hn G hG θ hθ
  exact ha n hn G (hab.trans hG) θ hθ

theorem nonsynchronousLocalMinimumExists_mono {a b : ℝ} (hab : a ≤ b)
    (hb : NonsynchronousLocalMinimumExists b) : NonsynchronousLocalMinimumExists a := by
  obtain ⟨n,hn,G,hG,θ,hθ,hns⟩ := hb
  exact ⟨n,hn,G,hab.trans hG,θ,hθ,hns⟩

theorem universalSynchronization_iff_not_exists (τ : ℝ) :
    UniversalSynchronization τ ↔ ¬ NonsynchronousLocalMinimumExists τ := by
  constructor
  · intro hU hE
    obtain ⟨n,hn,G,hG,θ,hθ,hns⟩ := hE
    exact hns (hU n hn G hG θ hθ)
  · intro hE n hn G hG θ hθ
    by_contra hns
    exact hE ⟨n,hn,G,hG,θ,hθ,hns⟩

theorem nonsynchronousLocalMinimumExists_iff_not_universal (τ : ℝ) :
    NonsynchronousLocalMinimumExists τ ↔ ¬ UniversalSynchronization τ := by
  classical
  constructor
  · intro hE hU
    exact (universalSynchronization_iff_not_exists τ).mp hU hE
  · intro hU
    by_contra hE
    exact hU ((universalSynchronization_iff_not_exists τ).mpr hE)

noncomputable def criticalConnectivity : ℝ :=
  sInf {τ : ℝ | UniversalSynchronization τ}

theorem synchronization_thresholds_nonempty :
    ({τ : ℝ | UniversalSynchronization τ} : Set ℝ).Nonempty :=
  ⟨3/4,universalSynchronization_three_quarters⟩

theorem synchronization_thresholds_lower (τ : ℝ) (hτ : UniversalSynchronization τ) :
    (27/40:ℝ) ≤ τ := by
  by_contra hh
  have hE := Circulant16Family.nonsynchronousLocalMinimumExists_lt_27_40 (lt_of_not_ge hh)
  exact (universalSynchronization_iff_not_exists τ).mp hτ hE

theorem synchronization_thresholds_bddBelow :
    BddBelow {τ : ℝ | UniversalSynchronization τ} :=
  ⟨27/40,fun τ hτ => synchronization_thresholds_lower τ hτ⟩

/-- Bounds on the infimum of the faithful all-finite-graph synchronization thresholds.
No assertion about attainment at the lower endpoint is made. -/
theorem criticalConnectivity_bounds :
    (27/40:ℝ) ≤ criticalConnectivity ∧ criticalConnectivity ≤ (3/4:ℝ) := by
  constructor
  · exact le_csInf synchronization_thresholds_nonempty synchronization_thresholds_lower
  · exact csInf_le synchronization_thresholds_bddBelow universalSynchronization_three_quarters

theorem nonsynchronousLocalMinimumExists_below_critical {τ : ℝ}
    (hτ : τ < criticalConnectivity) : NonsynchronousLocalMinimumExists τ := by
  apply (nonsynchronousLocalMinimumExists_iff_not_universal τ).mpr
  intro hU
  have hh : criticalConnectivity ≤ τ := csInf_le synchronization_thresholds_bddBelow hU
  linarith

theorem universalSynchronization_above_critical {τ : ℝ}
    (hτ : criticalConnectivity < τ) : UniversalSynchronization τ := by
  obtain ⟨a,ha,hat⟩ := exists_lt_of_csInf_lt synchronization_thresholds_nonempty hτ
  exact universalSynchronization_mono hat.le ha

#print axioms criticalConnectivity_bounds
#print axioms nonsynchronousLocalMinimumExists_below_critical
#print axioms universalSynchronization_above_critical

end KuramotoCore
