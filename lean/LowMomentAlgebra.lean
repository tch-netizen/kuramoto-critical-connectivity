import SecondMomentProjection

namespace KuramotoCore

/-- Scalar elimination used by the physical three-quarter theorem. -/
theorem lowMoment_zero (N M Y B : ℝ) (hN : 0 < N) (hM : 0 ≤ M)
    (_hY : 0 ≤ Y) (hB : 0 ≤ B) (hsmall : M ≤ N^2 / 16)
    (hlinear : N^2 - 2*M + Y^2 ≤ 4*B)
    (hquadratic : B^2 ≤ N^4/16 - N*M*(N-Y)/2) : M = 0 := by
  have hleft : 0 ≤ N^2-2*M+Y^2 := by nlinarith [sq_nonneg N, sq_nonneg Y]
  have hprod : 0 ≤ (4*B - (N^2-2*M+Y^2)) * (4*B + (N^2-2*M+Y^2)) := by
    apply mul_nonneg
    · linarith
    · linarith
  have hsquare : (N^2-2*M+Y^2)^2 ≤ 16*B^2 := by nlinarith
  have hcomp := mul_nonneg hM (sq_nonneg (Y-N/2))
  have hquartic : 2*N^2*M + (2*N^2-12*M)*Y^2 + 4*M^2 + Y^4 ≤ 0 := by
    nlinarith
  have hcoef : 0 ≤ 2*N^2-12*M := by nlinarith [sq_nonneg N]
  have hterms := mul_nonneg hcoef (sq_nonneg Y)
  have hNM : N^2*M ≤ 0 := by nlinarith [sq_nonneg M, sq_nonneg (Y^2)]
  have hM0 : M ≤ 0 := by
    by_contra hh
    have hp := mul_pos (sq_pos_of_pos hN) (lt_of_not_ge hh)
    linarith
  exact le_antisymm hM0 hM

#print axioms lowMoment_zero

end KuramotoCore
