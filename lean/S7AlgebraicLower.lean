import S7RationalBridge
import RationalTemplateFull
import ExplicitCandidate

open scoped BigOperators

namespace KuramotoCore.S7Analytic

theorem nonsynchronousLocalMinimumExists_lt_candidate {r τ : ℝ} (hr : 0 < r)
    (hroot : S7Algebra.polynomial r=0) (hτ : τ < S7Algebra.candidateValue r) :
    NonsynchronousLocalMinimumExists τ := by
  obtain ⟨q,w,h,hq,hh,hready⟩ := exists_rational_template hr hroot hτ
  obtain ⟨hd,hs,hp,hv,hc⟩ := hready
  apply RationalTemplate.nonsynchronousLocalMinimumExists_of_rational_full_template
    (S7Rational.mass q) (S7Rational.density q w h) (phase w h)
    (rational_mass_positive q hq) (rational_mass_sum q hq) ?_ ?_
    (rational_density_symm q w h) (rational_density_diag q w h hq) ?_ 0 ?_ ?_
    (phase_notSynchronous (w:ℝ) (h:ℝ)) τ ?_
  · intro i j
    have ht := (hd i j).1
    rw [← S7Rational.cast_density] at ht
    exact_mod_cast ht
  · intro i j
    have ht := (hd i j).2
    rw [← S7Rational.cast_density] at ht
    exact_mod_cast ht
  · intro i
    simpa only [S7Rational.cast_mass,S7Rational.cast_density] using hs i
  · intro y hy hn
    rw [rational_quotient]
    exact hp y (grounded_nonconstant y hy hn)
  · intro i
    rw [rational_coefficient]
    exact hv i
  · intro i
    simpa only [S7Rational.cast_mass,S7Rational.cast_density,closedDegree] using hc i

theorem criticalConnectivity_lower_candidate {r : ℝ} (hr : 0 < r)
    (hroot : S7Algebra.polynomial r=0) : S7Algebra.candidateValue r≤criticalConnectivity := by
  apply le_csInf synchronization_thresholds_nonempty
  intro τ hτ
  by_contra hn
  have hE := nonsynchronousLocalMinimumExists_lt_candidate hr hroot (lt_of_not_ge hn)
  exact (universalSynchronization_iff_not_exists τ).mp hτ hE

theorem nonsynchronousLocalMinimumExists_lt_mu0 {τ : ℝ} (hτ : τ < S7Explicit.mu0) :
    NonsynchronousLocalMinimumExists τ :=
  nonsynchronousLocalMinimumExists_lt_candidate S7Explicit.canonicalQ_spec.1
    S7Explicit.canonicalQ_spec.2.2 hτ

theorem mu0_le_criticalConnectivity : S7Explicit.mu0≤criticalConnectivity :=
  criticalConnectivity_lower_candidate S7Explicit.canonicalQ_spec.1 S7Explicit.canonicalQ_spec.2.2

theorem criticalConnectivity_lower_decimal : (6929077063/10000000000:ℝ) < criticalConnectivity :=
  S7Explicit.mu0_bounds.1.trans_le mu0_le_criticalConnectivity

end KuramotoCore.S7Analytic

#print axioms KuramotoCore.S7Analytic.nonsynchronousLocalMinimumExists_lt_candidate
#print axioms KuramotoCore.S7Analytic.criticalConnectivity_lower_candidate
#print axioms KuramotoCore.S7Analytic.mu0_le_criticalConnectivity
