import QuarterBudgetAbsorption
import QuarterAffineArrow

open scoped BigOperators

namespace KuramotoCore.QuarterKernel

/-- The actual finite coupling error can be absorbed at any prescribed
positive response tolerance, with explicit quadratic and linear width limits. -/
theorem coupling_error_absorb_parametric (E H ε τ A C : ℝ) (hE : 0≤E) (hH : 0≤H)
    (hτ : 0≤τ) (hquad : ε≤τ^2/1000000000) (hlinear : ε≤τ/100000)
    (herr : (A-C)^2≤13107200*ε*E*H)
    (hbudget : 0≤(1+28672*ε)*E+2*A+(1+128*ε)*H) :
    0≤(1+τ)*E+2*C+(1+τ)*H := by
  have hEH : 0≤E*H := mul_nonneg hE hH
  have heh := mul_le_mul_of_nonneg_right hquad hEH
  have hspread : 0≤τ^2*(E-H)^2 := mul_nonneg (sq_nonneg τ) (sq_nonneg (E-H))
  have hdiff_sq : (A-C)^2≤(τ*(E+H)/4)^2 := by
    nlinarith only [herr,heh,hspread]
  have hsum : 0≤τ*(E+H)/4 := by positivity
  have hdiff : A-C≤τ*(E+H)/4 := by
    nlinarith only [hdiff_sq,hsum]
  have he := mul_le_mul_of_nonneg_right hlinear hE
  have hh := mul_le_mul_of_nonneg_right hlinear hH
  have hτE := mul_nonneg hτ hE
  have hτH := mul_nonneg hτ hH
  nlinarith only [hbudget,hdiff,he,hh,hτE,hτH]

theorem parametric_response_increment (τ : ℝ) (hτ0 : 0≤τ) (hτ1 : τ≤1) :
    (1+τ)^2-1≤3*τ := by nlinarith

theorem parametric_response_tolerance (gap τ : ℝ)
    (hτ0 : 0≤τ) (hτ1 : τ≤1) (hτgap : τ≤gap/16) :
    (4/3 : ℝ)*((1+τ)^2-1)≤gap/4 := by
  have hh := parametric_response_increment τ hτ0 hτ1
  nlinarith only [hh,hτgap]

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.coupling_error_absorb_parametric
#print axioms KuramotoCore.QuarterKernel.parametric_response_tolerance
