import S7DensityBounds
import S7Algebra

open scoped BigOperators
open Filter Topology

namespace KuramotoCore.S7Analytic

noncomputable def varianceMargin (q w h : ℝ) (i : Fin 7) : ℝ :=
  mass q i+2*∑ j, min (cosine w h i j) 0*density q w h i j*mass q j

noncomputable def closedDegree (q w h : ℝ) (i : Fin 7) : ℝ :=
  ∑ j, density q w h i j*mass q j

theorem varianceMargin_zero {q : ℝ} (hq : 0 < q) (w : ℝ) (i : Fin 7) :
    varianceMargin q w 0 i=mass q i := by
  unfold varianceMargin
  simp_rw [density_zero hq]
  fin_cases i <;> norm_num [Fin.sum_univ_succ,cosine,directionCos,directionSin,
    S7Physical.stereoCos,S7Physical.stereoSin,baseDensity]

theorem varianceMargin_continuousAt {q : ℝ} (hq : 0 < q) (w : ℝ) (i : Fin 7) :
    ContinuousAt (fun h => varianceMargin q w h i) 0 := by
  unfold varianceMargin
  apply continuousAt_const.add
  apply continuousAt_const.mul
  apply tendsto_finset_sum
  intro j hj
  change ContinuousAt (fun h => min (cosine w h i j) 0*density q w h i j*mass q j) 0
  have hc := (cosine_continuous w i j).continuousAt (x:=0)
  have hd := (density_hasDerivAt hq w i j).continuousAt
  fun_prop

theorem eventually_varianceMargin_positive {q : ℝ} (hq : 0 < q) (w : ℝ) :
    ∀ᶠ h in 𝓝 (0:ℝ), ∀ i, 0 < varianceMargin q w h i := by
  apply Filter.eventually_all.mpr
  intro i
  have hp : 0 < varianceMargin q w 0 i := by rw [varianceMargin_zero hq]; exact mass_pos hq i
  exact (varianceMargin_continuousAt hq w i).eventually (lt_mem_nhds hp)

theorem closedDegree_zero_lower {q : ℝ} (hq : 0 < q) (hqu : q≤1) (w : ℝ) (i : Fin 7) :
    S7Algebra.candidateValue q≤closedDegree q w 0 i := by
  have hd : 0 < 7+q := by positivity
  unfold closedDegree
  simp_rw [density_zero hq]
  fin_cases i <;> simp [mass,baseDensity,S7Algebra.candidateValue,Fin.sum_univ_succ]
  all_goals apply (div_le_iff₀ hd).mpr
  all_goals field_simp
  all_goals nlinarith

theorem closedDegree_continuousAt {q : ℝ} (hq : 0 < q) (w : ℝ) (i : Fin 7) :
    ContinuousAt (fun h => closedDegree q w h i) 0 := by
  unfold closedDegree
  apply tendsto_finset_sum
  intro j hj
  exact (density_hasDerivAt hq w i j).continuousAt.mul continuousAt_const

theorem eventually_closedDegree_gt {q τ : ℝ} (hq : 0 < q) (hqu : q≤1)
    (hτ : τ < S7Algebra.candidateValue q) (w : ℝ) :
    ∀ᶠ h in 𝓝 (0:ℝ), ∀ i, τ < closedDegree q w h i := by
  apply Filter.eventually_all.mpr
  intro i
  exact (closedDegree_continuousAt hq w i).eventually
    (lt_mem_nhds (hτ.trans_le (closedDegree_zero_lower hq hqu w i)))

theorem density_diag {q : ℝ} (hq : 0 < q) (w h : ℝ) (i : Fin 7) : density q w h i i=1 := by
  have hn : neighborCode i i≠1 := by fin_cases i <;> norm_num [neighborCode]
  rw [density_off_neighbor hq w h i i hn]
  fin_cases i <;> rfl

theorem phase_notSynchronous (w h : ℝ) : ¬ Synchronous (phase w h) := by
  intro hs
  have hc := cos_sub_eq_one_of_synchronous hs 4 0
  have hp : phase w h 4-phase w h 0=Real.pi := by simp [phase]
  rw [hp,Real.cos_pi] at hc
  norm_num at hc

end KuramotoCore.S7Analytic

#print axioms KuramotoCore.S7Analytic.eventually_varianceMargin_positive
#print axioms KuramotoCore.S7Analytic.eventually_closedDegree_gt
#print axioms KuramotoCore.S7Analytic.phase_notSynchronous
