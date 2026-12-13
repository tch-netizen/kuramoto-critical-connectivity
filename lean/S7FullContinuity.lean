import S7FullScaled

open scoped BigOperators
open Filter Topology

namespace KuramotoCore.S7Analytic

theorem groupValue_continuous (i : Fin 7) : Continuous (fun y => groupValue y i) := by
  fin_cases i <;> simp [groupValue]
  all_goals fun_prop

theorem breathing_continuous (i : Fin 7) : Continuous (fun y => breathing y i) := by
  fin_cases i <;> simp [breathing]
  all_goals fun_prop

theorem displacement_continuous (i : Fin 7) :
    Continuous (fun z : ℝ×(Fin 6→ℝ) => displacement z.1 z.2 i) :=
  ((groupValue_continuous i).comp continuous_snd).add
    (continuous_fst.mul ((breathing_continuous i).comp continuous_snd))

theorem fullScaledForm_joint_continuousAt {q : ℝ} (hq : 0 < q) (w : ℝ) (y : Fin 6→ℝ) :
    ContinuousAt (fun z : ℝ×(Fin 6→ℝ) => fullScaledForm q w z.1 z.2) (0,y) := by
  have hg (i : Fin 7) : Continuous (fun z : ℝ×(Fin 6→ℝ) => groupValue z.2 i) :=
    (groupValue_continuous i).comp continuous_snd
  have hb (i : Fin 7) : Continuous (fun z : ℝ×(Fin 6→ℝ) => breathing z.2 i) :=
    (breathing_continuous i).comp continuous_snd
  have hc (i j : Fin 7) : Continuous (fun z : ℝ×(Fin 6→ℝ) => cosine w z.1 i j) :=
    (cosine_continuous w i j).comp continuous_fst
  have hs (i j : Fin 7) : Continuous (fun z : ℝ×(Fin 6→ℝ) => scaledCosine w z.1 i j) :=
    (scaledCosine_continuous w i j).comp continuous_fst
  have hr (i j : Fin 7) : ContinuousAt (fun z : ℝ×(Fin 6→ℝ) => scaledRepair q w z.1 i j) (0,y) :=
    ContinuousAt.comp (f:=fun z : ℝ×(Fin 6→ℝ) => z.1) (x:=(0,y))
      (scaledRepair_continuousAt hq w i j) continuous_fst.continuousAt
  have hp (i j : Fin 7) : Continuous (fun z : ℝ×(Fin 6→ℝ) => preScaledTerm q w z.1 z.2 i j) := by
    unfold preScaledTerm
    split_ifs <;> fun_prop
  have hd (i j : Fin 7) : ContinuousAt
      (fun z : ℝ×(Fin 6→ℝ) => correctionScaledTerm q w z.1 z.2 i j) (0,y) := by
    have hi := displacement_continuous i
    have hj := displacement_continuous j
    have hscaled := (hs i j).continuousAt (x:=(0,y))
    have hrepair := hr i j
    unfold correctionScaledTerm
    fun_prop
  unfold fullScaledForm preScaledForm
  apply ContinuousAt.add
  · apply continuousAt_const.mul
    apply tendsto_finset_sum
    intro i hi
    apply tendsto_finset_sum
    intro j hj
    exact (hp i j).continuousAt
  · apply continuousAt_const.mul
    apply tendsto_finset_sum
    intro i hi
    apply tendsto_finset_sum
    intro j hj
    exact hd i j

theorem groupValue_smul (r : ℝ) (y : Fin 6→ℝ) (i : Fin 7) :
    groupValue (fun k => r*y k) i=r*groupValue y i := by
  fin_cases i <;> simp [groupValue]

theorem breathing_smul (r : ℝ) (y : Fin 6→ℝ) (i : Fin 7) :
    breathing (fun k => r*y k) i=r*breathing y i := by
  fin_cases i <;> simp [breathing] <;> ring

theorem displacement_smul (h r : ℝ) (y : Fin 6→ℝ) (i : Fin 7) :
    displacement h (fun k => r*y k) i=r*displacement h y i := by
  simp only [displacement,groupValue_smul,breathing_smul]
  ring

theorem preScaledTerm_smul (q w h r : ℝ) (y : Fin 6→ℝ) (i j : Fin 7) :
    preScaledTerm q w h (fun k => r*y k) i j=r^2*preScaledTerm q w h y i j := by
  unfold preScaledTerm
  split_ifs
  all_goals simp only [groupValue_smul,breathing_smul,mul_zero]
  all_goals ring

theorem correctionScaledTerm_smul (q w h r : ℝ) (y : Fin 6→ℝ) (i j : Fin 7) :
    correctionScaledTerm q w h (fun k => r*y k) i j=r^2*correctionScaledTerm q w h y i j := by
  simp only [correctionScaledTerm,displacement_smul]
  ring

theorem fullScaledForm_smul (q w h r : ℝ) (y : Fin 6→ℝ) :
    fullScaledForm q w h (fun k => r*y k)=r^2*fullScaledForm q w h y := by
  unfold fullScaledForm preScaledForm
  simp_rw [preScaledTerm_smul,correctionScaledTerm_smul]
  simp only [← Finset.mul_sum]
  ring

end KuramotoCore.S7Analytic

#print axioms KuramotoCore.S7Analytic.fullScaledForm_joint_continuousAt
#print axioms KuramotoCore.S7Analytic.fullScaledForm_smul
