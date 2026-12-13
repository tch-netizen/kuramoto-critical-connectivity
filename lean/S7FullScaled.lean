import S7Modes
import S7RepairJets

open scoped BigOperators
open Filter Topology

namespace KuramotoCore.S7Analytic

noncomputable def scaledRepair (q w h : ℝ) (i j : Fin 7) : ℝ :=
  S7PathRepair.correction (scaledCorrection q w h) i j

theorem repair_eq_scaled {q : ℝ} (hq : 0 < q) (w h : ℝ) (i j : Fin 7) :
    S7PathRepair.correction (S7PathRepair.edgeCorrection (residual q w h) (gain q w h)) i j=
      h*scaledRepair q w h i j := by
  fin_cases i <;> fin_cases j <;> simp [S7PathRepair.correction,scaledRepair,edgeCorrection_eq_scaled hq]

theorem scaledRepair_zero {q : ℝ} (hq : 0 < q) (w : ℝ) (i j : Fin 7) :
    scaledRepair q w 0 i j=0 := by
  fin_cases i <;> fin_cases j <;> simp [scaledRepair,S7PathRepair.correction,scaledCorrection_zero hq]

theorem scaledRepair_off_neighbor (q w h : ℝ) (i j : Fin 7) (hn : neighborCode i j≠1) :
    scaledRepair q w h i j=0 := by
  fin_cases i <;> fin_cases j <;> norm_num [neighborCode,scaledRepair,S7PathRepair.correction] at hn ⊢

theorem scaledRepair_continuousAt {q : ℝ} (hq : 0 < q) (w : ℝ) (i j : Fin 7) :
    ContinuousAt (fun h => scaledRepair q w h i j) 0 := by
  have h0 := scaledCorrection_continuousAt hq w 0
  have h1 := scaledCorrection_continuousAt hq w 1
  have h2 := scaledCorrection_continuousAt hq w 2
  have h3 := scaledCorrection_continuousAt hq w 3
  have h4 := scaledCorrection_continuousAt hq w 4
  have h5 := scaledCorrection_continuousAt hq w 5
  fin_cases i <;> fin_cases j <;> simp only [scaledRepair,S7PathRepair.correction,Matrix.cons_val_zero,Matrix.cons_val_succ]
  all_goals first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact continuousAt_const

noncomputable def correctionScaledTerm (q w h : ℝ) (y : Fin 6→ℝ) (i j : Fin 7) : ℝ :=
  mass q i*mass q j*scaledRepair q w h i j*scaledCosine w h i j*
    (displacement h y i-displacement h y j)^2

noncomputable def fullScaledForm (q w h : ℝ) (y : Fin 6→ℝ) : ℝ :=
  preScaledForm q w h y+(1/2:ℝ)*∑ i, ∑ j, correctionScaledTerm q w h y i j

noncomputable def fullForm (q w h : ℝ) (y : Fin 6→ℝ) : ℝ :=
  (1/2:ℝ)*∑ i, ∑ j, mass q i*mass q j*density q w h i j*cosine w h i j*
    (displacement h y i-displacement h y j)^2

theorem correction_term_scaled {q : ℝ} (hq : 0 < q) (w h : ℝ) (y : Fin 6→ℝ) (i j : Fin 7) :
    mass q i*mass q j*S7PathRepair.correction
      (S7PathRepair.edgeCorrection (residual q w h) (gain q w h)) i j*cosine w h i j*
      (displacement h y i-displacement h y j)^2=h^2*correctionScaledTerm q w h y i j := by
  rw [repair_eq_scaled hq]
  by_cases hn : neighborCode i j=1
  · rw [cosine_eq_scaled w h i j hn]
    unfold correctionScaledTerm
    ring
  · simp [correctionScaledTerm,scaledRepair_off_neighbor q w h i j hn]

theorem fullForm_eq_scaled {q : ℝ} (hq : 0 < q) (w h : ℝ) (y : Fin 6→ℝ) :
    fullForm q w h y=h^2*fullScaledForm q w h y := by
  have he : fullForm q w h y=preliminaryForm q w h y+
      (1/2:ℝ)*∑ i, ∑ j, mass q i*mass q j*S7PathRepair.correction
        (S7PathRepair.edgeCorrection (residual q w h) (gain q w h)) i j*cosine w h i j*
        (displacement h y i-displacement h y j)^2 := by
    unfold fullForm preliminaryForm density
    simp_rw [mul_add,add_mul,Finset.sum_add_distrib]
    ring
  rw [he,preliminaryForm_eq_scaled]
  simp_rw [correction_term_scaled hq]
  simp only [← Finset.mul_sum]
  unfold fullScaledForm
  ring

theorem fullScaledForm_zero {q : ℝ} (hq : 0 < q) (w : ℝ) (y : Fin 6→ℝ) :
    fullScaledForm q w 0 y=preScaledForm q w 0 y := by
  simp [fullScaledForm,correctionScaledTerm,scaledRepair_zero hq]

theorem fullScaledForm_continuousAt {q : ℝ} (hq : 0 < q) (w : ℝ) (y : Fin 6→ℝ) :
    ContinuousAt (fun h => fullScaledForm q w h y) 0 := by
  unfold fullScaledForm
  apply (preScaledForm_continuous q w y).continuousAt.add
  apply continuousAt_const.mul
  apply tendsto_finset_sum
  intro i hi
  apply tendsto_finset_sum
  intro j hj
  change ContinuousAt (fun h => correctionScaledTerm q w h y i j) 0
  have hc := scaledRepair_continuousAt hq w i j
  have hs := (scaledCosine_continuous w i j).continuousAt (x:=0)
  unfold correctionScaledTerm displacement
  fun_prop

end KuramotoCore.S7Analytic

#print axioms KuramotoCore.S7Analytic.fullForm_eq_scaled
#print axioms KuramotoCore.S7Analytic.fullScaledForm_continuousAt
