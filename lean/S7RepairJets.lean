import S7AnalyticJets
import Mathlib.Analysis.Calculus.DSlope

open Filter Topology

namespace KuramotoCore.S7Analytic

theorem flow_hasDerivAt_zero {q : ℝ} (hq : 0<q) (w : ℝ) (i : Fin 6) :
    HasDerivAt (fun h => S7PathRepair.flow (residual q w h) i) 0 0 := by
  have h0 := residual_hasDerivAt_zero hq w 0
  have h2 := residual_hasDerivAt_zero hq w 2
  have h4 := residual_hasDerivAt_zero hq w 4
  have h6 := residual_hasDerivAt_zero hq w 6
  have h5 := residual_hasDerivAt_zero hq w 5
  have h3 := residual_hasDerivAt_zero hq w 3
  fin_cases i <;> simp only [S7PathRepair.flow,Matrix.cons_val_zero,Matrix.cons_val_succ]
  · simpa using h0.neg
  · simpa using h0.neg.sub h2
  · simpa using (h0.neg.sub h2).sub h4
  · simpa using ((h0.neg.sub h2).sub h4).sub h6
  · simpa using (((h0.neg.sub h2).sub h4).sub h6).sub h5
  · simpa using ((((h0.neg.sub h2).sub h4).sub h6).sub h5).sub h3

theorem edgeCorrection_zero {q : ℝ} (hq : 0<q) (w : ℝ) (i : Fin 6) :
    S7PathRepair.edgeCorrection (residual q w 0) (gain q w 0) i=0 := by
  fin_cases i <;> simp [S7PathRepair.edgeCorrection,S7PathRepair.flow,residual_zero hq]

theorem edgeCorrection_hasDerivAt_zero {q : ℝ} (hq : 0<q) (w : ℝ) (i : Fin 6) :
    HasDerivAt (fun h => S7PathRepair.edgeCorrection (residual q w h) (gain q w h) i) 0 0 := by
  obtain ⟨h02,h24,h46,h65,h53,h31⟩ := pathNonzero_zero hq w
  fin_cases i <;> simp only [S7PathRepair.edgeCorrection,Matrix.cons_val_zero,Matrix.cons_val_succ]
  · simpa [S7PathRepair.flow,residual_zero hq] using
      (flow_hasDerivAt_zero hq w 0).div (gain_hasDerivAt q w 0 2) h02
  · simpa [S7PathRepair.flow,residual_zero hq] using
      (flow_hasDerivAt_zero hq w 1).div (gain_hasDerivAt q w 2 4) h24
  · simpa [S7PathRepair.flow,residual_zero hq] using
      (flow_hasDerivAt_zero hq w 2).div (gain_hasDerivAt q w 4 6) h46
  · simpa [S7PathRepair.flow,residual_zero hq] using
      (flow_hasDerivAt_zero hq w 3).div (gain_hasDerivAt q w 6 5) h65
  · simpa [S7PathRepair.flow,residual_zero hq] using
      (flow_hasDerivAt_zero hq w 4).div (gain_hasDerivAt q w 5 3) h53
  · simpa [S7PathRepair.flow,residual_zero hq] using
      (flow_hasDerivAt_zero hq w 5).div (gain_hasDerivAt q w 3 1) h31

theorem correction_hasDerivAt_zero {q : ℝ} (hq : 0<q) (w : ℝ) (i j : Fin 7) :
    HasDerivAt (fun h => S7PathRepair.correction
      (S7PathRepair.edgeCorrection (residual q w h) (gain q w h)) i j) 0 0 := by
  have h0 := edgeCorrection_hasDerivAt_zero hq w 0
  have h1 := edgeCorrection_hasDerivAt_zero hq w 1
  have h2 := edgeCorrection_hasDerivAt_zero hq w 2
  have h3 := edgeCorrection_hasDerivAt_zero hq w 3
  have h4 := edgeCorrection_hasDerivAt_zero hq w 4
  have h5 := edgeCorrection_hasDerivAt_zero hq w 5
  fin_cases i <;> fin_cases j <;> simp only [S7PathRepair.correction,Matrix.cons_val_zero,Matrix.cons_val_succ]
  all_goals first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact hasDerivAt_const 0 0

theorem density_zero {q : ℝ} (hq : 0<q) (w : ℝ) (i j : Fin 7) :
    density q w 0 i j=baseDensity q i j := by
  unfold density preliminary
  simp only [zero_mul,add_zero]
  have he : S7PathRepair.edgeCorrection (residual q w 0) (gain q w 0)=fun _ => 0 := by
    funext k
    exact edgeCorrection_zero hq w k
  rw [he]
  fin_cases i <;> fin_cases j <;> simp [S7PathRepair.correction]

theorem density_hasDerivAt {q : ℝ} (hq : 0<q) (w : ℝ) (i j : Fin 7) :
    HasDerivAt (fun h => density q w h i j) (slopeDensity q w i j) 0 := by
  simpa [density] using (preliminary_hasDerivAt q w i j).add (correction_hasDerivAt_zero hq w i j)

noncomputable def scaledCorrection (q w h : ℝ) (i : Fin 6) : ℝ :=
  dslope (fun s => S7PathRepair.edgeCorrection (residual q w s) (gain q w s) i) 0 h

theorem scaledCorrection_zero {q : ℝ} (hq : 0<q) (w : ℝ) (i : Fin 6) :
    scaledCorrection q w 0 i=0 := by
  simp only [scaledCorrection,dslope_same,(edgeCorrection_hasDerivAt_zero hq w i).deriv]

theorem scaledCorrection_continuousAt {q : ℝ} (hq : 0<q) (w : ℝ) (i : Fin 6) :
    ContinuousAt (fun h => scaledCorrection q w h i) 0 :=
  continuousAt_dslope_same.mpr (edgeCorrection_hasDerivAt_zero hq w i).differentiableAt

theorem edgeCorrection_eq_scaled {q : ℝ} (hq : 0<q) (w h : ℝ) (i : Fin 6) :
    S7PathRepair.edgeCorrection (residual q w h) (gain q w h) i=h*scaledCorrection q w h i := by
  have hs := sub_smul_dslope
    (fun s => S7PathRepair.edgeCorrection (residual q w s) (gain q w s) i) 0 h
  simpa [edgeCorrection_zero hq,scaledCorrection] using hs.symm

end KuramotoCore.S7Analytic

#print axioms KuramotoCore.S7Analytic.density_hasDerivAt
#print axioms KuramotoCore.S7Analytic.scaledCorrection_continuousAt
