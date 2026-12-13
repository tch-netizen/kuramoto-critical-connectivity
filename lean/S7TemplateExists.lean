import S7RationalParameters
import S7RationalData

open scoped BigOperators
open Filter Topology

namespace KuramotoCore.S7Analytic

def TemplateReady (q w h τ : ℝ) : Prop :=
  (∀ i j, 0≤density q w h i j ∧ density q w h i j≤1) ∧
  (∀ i, (∑ j, density q w h i j*mass q j*Real.sin (phase w h i-phase w h j))=0) ∧
  (∀ x : Fin 7→ℝ, (∃ i j, x i≠x j) → 0 < quotient q w h x) ∧
  (∀ i, 0 < varianceMargin q w h i) ∧
  (∀ i, τ < closedDegree q w h i)

theorem exists_rational_template {r τ : ℝ} (hr : 0 < r)
    (hroot : S7Algebra.polynomial r=0) (hτ : τ < S7Algebra.candidateValue r) :
    ∃ q w h : ℚ, 0 < (q:ℝ) ∧ 0 < (h:ℝ) ∧ TemplateReady q w h τ := by
  obtain ⟨q,w,hA,hqτ⟩ := exists_rational_parameters hr hroot hτ
  obtain ⟨hql,hqu,hwl,hwu,hP,hM,hB⟩ := hA
  have hq : 0 < (q:ℝ) := by linarith
  have hqu1 : (q:ℝ)≤1 := by linarith
  have he : ∀ᶠ h in 𝓝 (0:ℝ), 0 < h → TemplateReady q w h τ := by
    filter_upwards [eventually_density_bounds hql hqu hwl hwu,
      eventually_stationary hq (w:ℝ),eventually_quotient_positive hq hP hM hB,
      eventually_varianceMargin_positive hq (w:ℝ),eventually_closedDegree_gt hq hqu1 hqτ (w:ℝ)]
      with h hd hs hp hv hc hh
    exact ⟨hd hh,hs,hp hh.ne',hv,hc⟩
  obtain ⟨h,hh,hready⟩ := exists_pos_rat_of_eventually he
  exact ⟨q,w,h,hq,hh,hready hh⟩

end KuramotoCore.S7Analytic

#print axioms KuramotoCore.S7Analytic.exists_rational_template
