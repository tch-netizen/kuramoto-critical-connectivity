import ExplicitCandidate

namespace KuramotoCore.S7Explicit

/-- Integer polynomial directly in the proposed connectivity value. -/
def muPolynomial (x : ℝ) : ℝ :=
  312976*x^8-1211776*x^7+2547752*x^6-3537088*x^5+
    3260545*x^4-1949592*x^3+724012*x^2-151504*x+13636

noncomputable def inverseParameter (x : ℝ) : ℝ := (7*x-4)/(2-x)

theorem forward_polynomial_identity (q : ℝ) (hq : 7+q≠0) :
    (7+q)^8*muPolynomial (S7Algebra.candidateValue q)=1562500*S7Algebra.polynomial q := by
  unfold muPolynomial S7Algebra.candidateValue S7Algebra.polynomial
  field_simp
  ring

theorem inverse_polynomial_identity (x : ℝ) (hx : 2-x≠0) :
    (2-x)^8*S7Algebra.polynomial (inverseParameter x)=64*muPolynomial x := by
  unfold inverseParameter S7Algebra.polynomial muPolynomial
  field_simp
  ring

theorem inverseParameter_interval {x : ℝ} (hx0 : 69/100<x) (hx1 : x<7/10) :
    0 < inverseParameter x ∧ inverseParameter x < 1 := by
  have hd : 0<2-x := by linarith
  unfold inverseParameter
  constructor
  · apply div_pos _ hd
    linarith
  · apply (div_lt_one hd).mpr
    linarith

theorem mu0_polynomial : muPolynomial mu0=0 := by
  have hd : 7+canonicalQ≠0 := ne_of_gt (by linarith [canonicalQ_spec.1])
  have h := forward_polynomial_identity canonicalQ hd
  rw [canonicalQ_spec.2.2,mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 8 hd)

theorem muPolynomial_root_unique {x : ℝ} (hx0 : 69/100<x) (hx1 : x<7/10)
    (hz : muPolynomial x=0) : x=mu0 := by
  have hd : 0<2-x := by linarith
  have hi := inverse_polynomial_identity x (ne_of_gt hd)
  rw [hz,mul_zero] at hi
  have hP := (mul_eq_zero.mp hi).resolve_left (pow_ne_zero 8 (ne_of_gt hd))
  have hq := inverseParameter_interval hx0 hx1
  have he := mu0_eq_of_root hq.1 hq.2 hP
  have hqden : 7+inverseParameter x≠0 := ne_of_gt (by linarith [hq.1])
  have hmul : inverseParameter x*(2-x)=7*x-4 := by
    unfold inverseParameter
    exact div_mul_cancel₀ _ (ne_of_gt hd)
  rw [he]
  apply (eq_div_iff hqden).mpr
  nlinarith only [hmul]

/-- The explicit candidate is the unique root of a stated integer polynomial
inside an explicit rational interval; its definition uses only a scalar cut. -/
theorem mu0_unique_root :
    ∃! x : ℝ, (6929077063/10000000000:ℝ)<x ∧
      x<(6929077064/10000000000:ℝ) ∧ muPolynomial x=0 := by
  refine ⟨mu0,⟨mu0_bounds.1,mu0_bounds.2,mu0_polynomial⟩,?_⟩
  intro x hx
  exact muPolynomial_root_unique (by linarith [hx.1]) (by linarith [hx.2.1]) hx.2.2

end KuramotoCore.S7Explicit

#print axioms KuramotoCore.S7Explicit.mu0_polynomial
#print axioms KuramotoCore.S7Explicit.mu0_unique_root
