import Round12Exact

open KuramotoCore

namespace KuramotoVerification

theorem criticalConnectivity_eq :
    criticalConnectivity = S7Explicit.mu0 :=
  _root_.criticalConnectivity_eq

theorem universalSynchronization_iff_critical_le (τ : ℝ) :
    UniversalSynchronization τ ↔ criticalConnectivity ≤ τ :=
  KuramotoCore.universalSynchronization_iff_critical_le τ

theorem nonsynchronousLocalMinimumExists_lt_mu0 {τ : ℝ} (hτ : τ < S7Explicit.mu0) :
    NonsynchronousLocalMinimumExists τ :=
  S7Analytic.nonsynchronousLocalMinimumExists_lt_mu0 hτ

theorem universalSynchronization_at_critical :
    UniversalSynchronization criticalConnectivity :=
  KuramotoCore.universalSynchronization_at_critical

theorem mu0_unique_root :
    ∃! x : ℝ, (6929077063/10000000000:ℝ)<x ∧
      x<(6929077064/10000000000:ℝ) ∧ S7Explicit.muPolynomial x=0 :=
  S7Explicit.mu0_unique_root

theorem threshold_spec :
    ∃ x : ℝ, S7Explicit.muPolynomial x = 0 ∧
      6929077063/10000000000 < x ∧ x < 6929077064/10000000000 ∧
      criticalConnectivity = x ∧
      (∀ y : ℝ, 6929077063/10000000000 < y → y < 6929077064/10000000000 →
        S7Explicit.muPolynomial y = 0 → y = x) ∧
      (∀ τ > x, UniversalSynchronization τ) ∧
      (∀ τ < x, NonsynchronousLocalMinimumExists τ) :=
  by
  refine ⟨S7Explicit.mu0, S7Explicit.mu0_polynomial, S7Explicit.mu0_bounds.1,
    S7Explicit.mu0_bounds.2, criticalConnectivity_eq, ?_, ?_, ?_⟩
  · intro y hy0 hy1 hy
    exact mu0_unique_root.unique ⟨hy0, hy1, hy⟩
      ⟨S7Explicit.mu0_bounds.1, S7Explicit.mu0_bounds.2, S7Explicit.mu0_polynomial⟩
  · intro τ hτ
    exact (universalSynchronization_iff_critical_le τ).mpr
      (criticalConnectivity_eq.le.trans hτ.le)
  · exact fun _ hτ => nonsynchronousLocalMinimumExists_lt_mu0 hτ

end KuramotoVerification
