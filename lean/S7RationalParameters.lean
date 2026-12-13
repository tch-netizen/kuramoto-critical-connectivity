import S7QuotientLimit
import S7TemplateMargins

open Filter Topology

namespace KuramotoCore.S7Analytic

theorem exists_rat_lt_of_eventually {P : ℝ→Prop} {x : ℝ} (hP : ∀ᶠ y in 𝓝 x, P y) :
    ∃ r : ℚ, (r:ℝ)<x ∧ P r := by
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp hP
  obtain ⟨r,hrl,hru⟩ := exists_rat_btwn (show x-ε < x by linarith)
  refine ⟨r,hru,he ?_⟩
  rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hru)]
  linarith

theorem exists_pos_rat_of_eventually {P : ℝ→Prop} (hP : ∀ᶠ y in 𝓝 (0:ℝ), P y) :
    ∃ r : ℚ, 0 < (r:ℝ) ∧ P r := by
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp hP
  obtain ⟨r,hrl,hru⟩ := exists_rat_btwn hε
  refine ⟨r,hrl,he ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_pos hrl]
  exact hru

def Admissible (q w : ℝ) : Prop :=
  16/25≤q ∧ q≤3253/5000 ∧ 139/100≤w ∧ w≤7/5 ∧
  0 < S7Corner.f q w+S7Corner.e q w ∧
  0 < S7Corner.f q w-S7Corner.e q w ∧
  0 < S7Corner.b33 q w*(S7Corner.f q w-S7Corner.e q w)-
    S7Corner.f q w*(S7Corner.f q w+S7Corner.e q w)

theorem exists_rational_parameters {r τ : ℝ} (hr : 0 < r)
    (hroot : S7Algebra.polynomial r=0) (hτ : τ < S7Algebra.candidateValue r) :
    ∃ q w : ℚ, Admissible q w ∧ τ < S7Algebra.candidateValue q := by
  obtain ⟨hrl,hru⟩ := S7Algebra.root_rational_bounds hr hroot
  obtain ⟨hf,he,hwl,hwu⟩ := S7Corner.root_corner hr hroot
  have hc : ContinuousAt S7Algebra.candidateValue r := by
    have hd : 7+r≠0 := by positivity
    unfold S7Algebra.candidateValue
    exact (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).div
      (continuousAt_const.add continuousAt_id) hd
  have hqevent : ∀ᶠ q in 𝓝 r,
      r-1/100 < q ∧ (16/25:ℝ)<q ∧ q<3253/5000 ∧ τ < S7Algebra.candidateValue q := by
    filter_upwards [lt_mem_nhds (show r-1/100 < r by linarith),
      lt_mem_nhds (show (16/25:ℝ)<r by linarith),
      gt_mem_nhds (show r<(3253/5000:ℝ) by linarith),hc.eventually (lt_mem_nhds hτ)]
      with q h1 h2 h3 h4
    exact ⟨h1,h2,h3,h4⟩
  obtain ⟨q,hqr,hqdist,hql,hqu,hqτ⟩ := exists_rat_lt_of_eventually hqevent
  have hmin := S7Corner.leading_minors_positive
    (show (13/20:ℝ)≤r by linarith) (show r≤(3253/5000:ℝ) by linarith)
    hwl.le hwu.le (show 0 < r-(q:ℝ) by linarith)
    (show r-(q:ℝ)≤1/100 by linarith) hf he
  have hid : r-(r-(q:ℝ))=q := by ring
  rw [hid] at hmin
  have hcP : Continuous (fun w => S7Corner.f (q:ℝ) w+S7Corner.e (q:ℝ) w) := by
    unfold S7Corner.f S7Corner.e
    fun_prop
  have hcM : Continuous (fun w => S7Corner.f (q:ℝ) w-S7Corner.e (q:ℝ) w) := by
    unfold S7Corner.f S7Corner.e
    fun_prop
  have hcB : Continuous (fun w => S7Corner.b33 (q:ℝ) w*(S7Corner.f (q:ℝ) w-S7Corner.e (q:ℝ) w)-
      S7Corner.f (q:ℝ) w*(S7Corner.f (q:ℝ) w+S7Corner.e (q:ℝ) w)) := by
    unfold S7Corner.b33 S7Corner.f S7Corner.e
    fun_prop
  have hwevent : ∀ᶠ w in 𝓝 (S7Corner.wAt r), Admissible (q:ℝ) w := by
    filter_upwards [lt_mem_nhds hwl,gt_mem_nhds hwu,
      hcP.continuousAt.eventually (lt_mem_nhds hmin.1),
      hcM.continuousAt.eventually (lt_mem_nhds hmin.2.1),
      hcB.continuousAt.eventually (lt_mem_nhds hmin.2.2)] with w hw1 hw2 hp hm hb
    exact ⟨hql.le,hqu.le,hw1.le,hw2.le,hp,hm,hb⟩
  obtain ⟨w,hwlt,hw⟩ := exists_rat_lt_of_eventually hwevent
  exact ⟨q,w,hw,hqτ⟩

end KuramotoCore.S7Analytic

#print axioms KuramotoCore.S7Analytic.exists_rational_parameters
