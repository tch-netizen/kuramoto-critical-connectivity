import S7CornerAlgebra
import ExplicitCandidate

namespace KuramotoCore.QuarterKernel

/-- Denominator-cleared cosine budget on the regular S7 parent curve. -/
def s7CosineBudget (q w : ℝ) : ℝ :=
  4*(2+w^2)-(2*(1-q)^2*w^2+(2*(1+q)*w-2*(1-q))^2)

/-- Denominator-cleared sine budget on the same shared-profile curve. -/
def s7SineBudget (q w : ℝ) : ℝ :=
  4*(2+w^2)-2*(2*(1+q)-(1-q)*w)^2

theorem s7_budget_identities (q w : ℝ) :
    s7CosineBudget q w=2*(S7Corner.f q w+S7Corner.e q w) ∧
    s7SineBudget q w=2*(S7Corner.f q w-S7Corner.e q w) := by
  unfold s7CosineBudget s7SineBudget S7Corner.f S7Corner.e
  constructor <;> ring

theorem wAt_ge_one {q : ℝ} (hql : 13/20≤q) (hqu : q<1) : 1≤S7Corner.wAt q := by
  have hq0 : 0≤q := by linarith
  have hqm : 0<1-q := by linarith
  have hd : 0<4*(1-q)*(q+1)^3 := by positivity
  unfold S7Corner.wAt
  apply (le_div_iff₀ hd).mpr
  by_cases hq7 : q≤7/10
  · have h2 : (13/20:ℝ)^2≤q^2 := by gcongr
    have h3 : (13/20:ℝ)^3≤q^3 := by gcongr
    have h4 : (13/20:ℝ)^4≤q^4 := by gcongr
    nlinarith only [h2,h3,h4,hq7]
  · have hq7' : (7/10:ℝ)≤q := by linarith
    have h2 : (7/10:ℝ)^2≤q^2 := by gcongr
    have h3 : (7/10:ℝ)^3≤q^3 := by gcongr
    have h4 : (7/10:ℝ)^4≤q^4 := by gcongr
    nlinarith only [h2,h3,h4,hqu]

theorem budget_elimination (q w : ℝ) (hqm : q≠1) (hqp : q≠-1) :
    (1+2*q-q^2)*(S7Corner.f q w+S7Corner.e q w)+
      (3*q^2+2*q+1)*(S7Corner.f q w-S7Corner.e q w)=
      8*(1-q)*(q+1)^3*(w-S7Corner.wAt q) := by
  have hm : 1-q≠0 := by intro h; apply hqm; linarith
  have hp : q+1≠0 := by intro h; apply hqp; linarith
  unfold S7Corner.f S7Corner.e S7Corner.wAt
  field_simp
  ring

theorem plus_decreasing_above_one {q a b : ℝ} (hq : 13/20≤q) (ha : 1≤a) (hab : a≤b) :
    S7Corner.f q b+S7Corner.e q b≤S7Corner.f q a+S7Corner.e q a := by
  have hA : 3≤3*q^2+2*q+1 := by nlinarith [sq_nonneg (q-13/20)]
  have hC : 4*(1-q^2)≤4 := by nlinarith [sq_nonneg q]
  have hsum : 2≤a+b := by linarith
  have hprod := mul_le_mul hA hsum (by norm_num : (0:ℝ)≤2) (by linarith : 0≤3*q^2+2*q+1)
  have hcoef : 4*(1-q^2)-(3*q^2+2*q+1)*(a+b)≤0 := by linarith
  have hn := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab) hcoef
  have hid : (S7Corner.f q b+S7Corner.e q b)-(S7Corner.f q a+S7Corner.e q a)=
      (b-a)*(4*(1-q^2)-(3*q^2+2*q+1)*(a+b)) := by
    unfold S7Corner.f S7Corner.e
    ring
  linarith only [hn,hid]

theorem s7_two_budget_parameter_cap {q w : ℝ} (hq : 0<q) (hqu : q≤1)
    (hc : 0≤s7CosineBudget q w) (hs : 0≤s7SineBudget q w) : q≤S7Explicit.canonicalQ := by
  obtain ⟨hcId,hsId⟩ := s7_budget_identities q w
  have hP : 0≤S7Corner.f q w+S7Corner.e q w := by linarith
  have hM : 0≤S7Corner.f q w-S7Corner.e q w := by linarith
  have hq1 : q<1 := by
    by_contra hn
    have heq : q=1 := by linarith
    subst q
    unfold S7Corner.f S7Corner.e at hP hM
    nlinarith [sq_nonneg w]
  by_contra hn
  have hqr : S7Explicit.canonicalQ<q := lt_of_not_ge hn
  have hr := S7Explicit.canonicalQ_spec
  have hrootBounds := S7Algebra.root_rational_bounds hr.1 hr.2.2
  have hql : 13/20≤q := by linarith
  have hqneg : q≠-1 := by linarith
  have hpoly := S7Algebra.scaled_polynomial_strict hr.1 hqr
  rw [hr.2.2,mul_zero,sub_zero] at hpoly
  have hpolypos : 0<S7Algebra.polynomial q :=
    (mul_pos_iff_of_pos_left (sq_pos_of_pos hr.1)).mp hpoly
  have hA : 0≤3*q^2+2*q+1 := by positivity
  have hB : 0≤1+2*q-q^2 := by nlinarith [sq_nonneg (1-q)]
  have hcomb := add_nonneg (mul_nonneg hB hP) (mul_nonneg hA hM)
  rw [budget_elimination q w hq1.ne hqneg] at hcomb
  have hqm : 0<1-q := by linarith
  have hqmsq : 0<(q-1)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hq1.ne)
  have hfactor : 0<8*(1-q)*(q+1)^3 := by positivity
  have hw : S7Corner.wAt q≤w := by
    have hh := (mul_nonneg_iff_of_pos_left hfactor).mp hcomb
    linarith only [hh]
  have hF : S7Corner.f q (S7Corner.wAt q)<0 := by
    rw [S7Corner.f_at_wAt q hq1.ne hqneg]
    apply div_neg_of_neg_of_pos
    · exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hq)) hpolypos
    · positivity
  have hE : S7Corner.e q (S7Corner.wAt q)<0 := by
    rw [S7Corner.e_at_wAt q hq1.ne hqneg]
    apply div_neg_of_neg_of_pos (neg_neg_of_pos hpolypos)
    positivity
  have hmono := plus_decreasing_above_one hql (wAt_ge_one hql hq1) hw
  linarith only [hF,hE,hmono,hP]

/-- Exact cap for this regular-parent, shared-profile subclass only. -/
theorem s7_two_budget_degree_cap {q w : ℝ} (hq : 0<q) (hqu : q≤1)
    (hc : 0≤s7CosineBudget q w) (hs : 0≤s7SineBudget q w) :
    S7Algebra.candidateValue q≤S7Explicit.mu0 := by
  have hle := s7_two_budget_parameter_cap hq hqu hc hs
  have hr := S7Explicit.canonicalQ_spec.1
  unfold S7Explicit.mu0 S7Algebra.candidateValue
  apply (div_le_div_iff₀ (by positivity : 0<7+q) (by positivity : 0<7+S7Explicit.canonicalQ)).mpr
  nlinarith only [hle]

theorem s7_root_budgets_zero :
    s7CosineBudget S7Explicit.canonicalQ (S7Corner.wAt S7Explicit.canonicalQ)=0 ∧
    s7SineBudget S7Explicit.canonicalQ (S7Corner.wAt S7Explicit.canonicalQ)=0 := by
  obtain ⟨hf,he,_,_⟩ := S7Corner.root_corner S7Explicit.canonicalQ_spec.1 S7Explicit.canonicalQ_spec.2.2
  obtain ⟨hc,hs⟩ := s7_budget_identities S7Explicit.canonicalQ (S7Corner.wAt S7Explicit.canonicalQ)
  constructor <;> simp_all

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.s7_two_budget_degree_cap
#print axioms KuramotoCore.QuarterKernel.s7_root_budgets_zero
