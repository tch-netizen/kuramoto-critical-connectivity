import S7Template

open scoped BigOperators

namespace KuramotoCore.S7PathRepair

def flow (r : Fin 7→ℝ) : Fin 6→ℝ :=
  ![-r 0,-r 0-r 2,-r 0-r 2-r 4,-r 0-r 2-r 4-r 6,
    -r 0-r 2-r 4-r 6-r 5,-r 0-r 2-r 4-r 6-r 5-r 3]

noncomputable def edgeCorrection (r : Fin 7→ℝ) (W : Fin 7→Fin 7→ℝ) : Fin 6→ℝ :=
  ![flow r 0/W 0 2,flow r 1/W 2 4,flow r 2/W 4 6,
    flow r 3/W 6 5,flow r 4/W 5 3,flow r 5/W 3 1]

def correction (d : Fin 6→ℝ) : Fin 7→Fin 7→ℝ :=
  ![![0,0,d 0,0,0,0,0], ![0,0,0,d 5,0,0,0],
    ![d 0,0,0,0,d 1,0,0], ![0,d 5,0,0,0,d 4,0],
    ![0,0,d 1,0,0,0,d 2], ![0,0,0,d 4,0,0,d 3],
    ![0,0,0,0,d 2,d 3,0]]

theorem correction_symm (d : Fin 6→ℝ) (i j : Fin 7) :
    correction d i j=correction d j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem correction_diag (d : Fin 6→ℝ) (i : Fin 7) : correction d i i=0 := by
  fin_cases i <;> rfl

theorem repairs_residual (r : Fin 7→ℝ) (W : Fin 7→Fin 7→ℝ)
    (hzero : ∑ i, r i=0) (hanti : ∀ i j, W j i= -W i j)
    (h02 : W 0 2≠0) (h24 : W 2 4≠0) (h46 : W 4 6≠0)
    (h65 : W 6 5≠0) (h53 : W 5 3≠0) (h31 : W 3 1≠0) (i : Fin 7) :
    r i+∑ j, correction (edgeCorrection r W) i j*W i j=0 := by
  have h0 : edgeCorrection r W 0*W 0 2=flow r 0 := by
    simp [edgeCorrection,h02]
  have h1 : edgeCorrection r W 1*W 2 4=flow r 1 := by
    simp [edgeCorrection,h24]
  have h2 : edgeCorrection r W 2*W 4 6=flow r 2 := by
    simp [edgeCorrection,h46]
  have h3 : edgeCorrection r W 3*W 6 5=flow r 3 := by
    simp [edgeCorrection,h65]
  have h4 : edgeCorrection r W 4*W 5 3=flow r 4 := by
    simp [edgeCorrection,h53]
  have h5 : edgeCorrection r W 5*W 3 1=flow r 5 := by
    simp [edgeCorrection,h31]
  simp [flow] at h0 h1 h2 h3 h4 h5
  simp [Fin.sum_univ_succ] at hzero
  fin_cases i <;> simp [correction,Fin.sum_univ_succ]
  all_goals try rw [hanti 3 1]
  all_goals try rw [hanti 0 2]
  all_goals try rw [hanti 5 3]
  all_goals try rw [hanti 2 4]
  all_goals try rw [hanti 6 5]
  all_goals try rw [hanti 4 6]
  all_goals nlinarith only [h0,h1,h2,h3,h4,h5,hzero]

end KuramotoCore.S7PathRepair

#print axioms KuramotoCore.S7PathRepair.repairs_residual
