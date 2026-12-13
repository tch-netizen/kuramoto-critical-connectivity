import QuarterHardResponse
import Mathlib.Algebra.QuadraticDiscriminant

namespace KuramotoCore.QuarterKernel

def fourCycleForm (g0 g1 g2 g3 v0 v1 v2 v3 : ℝ) : ℝ :=
  g0*(v0-v1)^2+g1*(v1-v2)^2+g2*(v2-v3)^2+g3*(v3-v0)^2

theorem quadratic_zero_constant_linear_zero (a b : ℝ)
    (h : ∀ t : ℝ,0 ≤ a*t^2+b*t) : b=0 := by
  have hd := discrim_le_zero (a:=a) (b:=b) (c:=0) (fun t => by simpa [pow_two] using h t)
  simp only [discrim,mul_zero,sub_zero] at hd
  nlinarith only [hd,sq_nonneg b]

/-- A zero-sum signed four-cycle cannot be PSD unless all four curvatures vanish.
The zero-sum hypothesis is separate from, and weaker than, individual balance. -/
theorem four_cycle_psd_zero (g0 g1 g2 g3 : ℝ) (hg : g0+g1+g2+g3=0)
    (hPSD : ∀ v0 v1 v2 v3,0 ≤ fourCycleForm g0 g1 g2 g3 v0 v1 v2 v3) :
    g0=0 ∧ g1=0 ∧ g2=0 ∧ g3=0 := by
  have h01 : 2*(g1-g0)=0 := quadratic_zero_constant_linear_zero (g0+g1) _ (by
    intro t
    have hh := hPSD 1 t (-1) 0
    unfold fourCycleForm at hh
    nlinarith only [hh,hg])
  have h23 : 2*(g2-g3)=0 := quadratic_zero_constant_linear_zero (g2+g3) _ (by
    intro t
    have hh := hPSD 1 0 (-1) t
    unfold fourCycleForm at hh
    nlinarith only [hh,hg])
  have h03 : 2*(g3-g0)=0 := quadratic_zero_constant_linear_zero (g0+g3) _ (by
    intro t
    have hh := hPSD t 1 0 (-1)
    unfold fourCycleForm at hh
    nlinarith only [hh,hg])
  constructor
  · linarith only [hg,h01,h23,h03]
  constructor
  · linarith only [hg,h01,h23,h03]
  constructor <;> linarith only [hg,h01,h23,h03]

/-- Nonnegative opposite-edge creation cannot repair the zero-sum first-order
cycle. PSD forces both opposite penalties and all cycle coefficients to vanish. -/
theorem first_order_cycle_gate (g0 g1 g2 g3 a b : ℝ)
    (hg : g0+g1+g2+g3=0) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hPSD : ∀ v0 v1 v2 v3,0 ≤ fourCycleForm g0 g1 g2 g3 v0 v1 v2 v3-
      a*(v0-v2)^2-b*(v1-v3)^2) :
    a=0 ∧ b=0 ∧ g0=0 ∧ g1=0 ∧ g2=0 ∧ g3=0 := by
  have ha0 : a=0 := by
    have hh := hPSD 1 0 (-1) 0
    norm_num [fourCycleForm] at hh
    linarith only [hh,hg,ha]
  have hb0 : b=0 := by
    have hh := hPSD 0 1 0 (-1)
    norm_num [fourCycleForm] at hh
    linarith only [hh,hg,hb]
  refine ⟨ha0,hb0,?_⟩
  apply four_cycle_psd_zero g0 g1 g2 g3 hg
  intro v0 v1 v2 v3
  simpa [ha0,hb0] using hPSD v0 v1 v2 v3

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.four_cycle_psd_zero
#print axioms KuramotoCore.QuarterKernel.first_order_cycle_gate
