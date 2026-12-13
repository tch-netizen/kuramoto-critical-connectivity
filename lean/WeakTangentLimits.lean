import WeakTangentBounds

namespace KuramotoCore.QuarterKernel.WeakTangent
open RationalInterval

theorem A_pos : 0<A := by linarith only [A_box.1]
theorem d_pos : 0<d := by linarith only [d_box.1]
theorem c_pos : 0<c := by linarith only [c_box.1]
theorem w_pos : 0<w := by linarith only [w_box.1]
theorem w_sq : 1≤w^2 ∧ w^2≤2 := by
  rw [sq]
  apply mul_bounds w_box w_box <;> norm_num

theorem delta_bound (m : Fin 4→ℝ) (i : Fin 4) : |delta m i|≤shift m := by
  unfold shift
  fin_cases i
  · exact le_max_of_le_left (le_max_left _ _)
  · exact le_max_of_le_left (le_max_right _ _)
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_right _ _)

theorem shift_nonneg (m : Fin 4→ℝ) : 0≤shift m :=
  (abs_nonneg _).trans (delta_bound m 0)

theorem shift_le (m : Fin 4→ℝ) (L : ℝ) (hx : ∀i,|delta m i|≤L) : shift m≤L :=
  max_le (max_le (hx 0) (hx 1)) (max_le (hx 2) (hx 3))

theorem kCos_bound (i : Fin 4) : |kCos i|≤3 := by
  fin_cases i
  · exact (show |(0:ℝ)|≤3 by norm_num)
  · change |-KC|≤3
    rw [abs_le]
    constructor <;> linarith only [KC_box.1,KC_box.2]
  · exact (show |(0:ℝ)|≤3 by norm_num)
  · exact abs_le.mpr (show -3≤KC ∧ KC≤3 by constructor <;> linarith only [KC_box.1,KC_box.2])

theorem kSin_bound (i : Fin 4) : |kSin i|≤3 := by
  have h₀ : |K0|≤3 := by rw [abs_le]; constructor <;> linarith only [K0_box.1,K0_box.2]
  have h₁ : |-K1|≤3 := by rw [abs_le]; constructor <;> linarith only [K1_box.1,K1_box.2]
  have h₂ : |-K2|≤3 := by rw [abs_le]; constructor <;> linarith only [K2_box.1,K2_box.2]
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₁

theorem gR_bound (i : Fin 4) : |gR i|≤3 := by
  fin_cases i
  · exact abs_le.mpr (show -3≤K0 ∧ K0≤3 by constructor <;> linarith only [K0_box.1,K0_box.2])
  · exact abs_le.mpr (show -3≤g1p ∧ g1p≤3 by constructor <;> linarith only [g1p_box.1,g1p_box.2])
  · exact abs_le.mpr (show -3≤K2 ∧ K2≤3 by constructor <;> linarith only [K2_box.1,K2_box.2])
  · exact abs_le.mpr (show -3≤g1 ∧ g1≤3 by constructor <;> linarith only [g1_box.1,g1_box.2])

theorem gL_bound (i : Fin 4) : |gL i|≤3 := by
  fin_cases i
  · exact gR_bound 0
  · exact gR_bound 3
  · exact gR_bound 2
  · exact gR_bound 1

theorem a0_box : 3977797/1000000≤a 0 ∧ a 0≤3977800/1000000 := by
  have hh : 1961871/1000000≤K0*K0 ∧ K0*K0≤1961873/1000000 := by
    apply mul_bounds K0_box K0_box <;> norm_num
  change 3977797/1000000≤P+(A*0^2+K0^2) ∧ P+(A*0^2+K0^2)≤3977800/1000000
  unfold P
  constructor <;> linarith only [A_box.1,A_box.2,hh.1,hh.2]

theorem a1_box : 4084693/1000000≤a 1 ∧ a 1≤4084699/1000000 := by
  have hh : 2009085/1000000≤A*KC*KC ∧ A*KC*KC≤2009088/1000000 := by
    apply mul_bounds AKC_box KC_box <;> norm_num
  have hk : 59682/1000000≤K1*K1 ∧ K1*K1≤59683/1000000 := by
    apply mul_bounds K1_box K1_box <;> norm_num
  change 4084693/1000000≤P+(A*(-KC)^2+(-K1)^2) ∧ P+(A*(-KC)^2+(-K1)^2)≤4084699/1000000
  unfold P
  constructor <;> linarith only [A_box.1,A_box.2,hh.1,hh.2,hk.1,hk.2]

theorem a2_box : 6907/1000≤a 2 ∧ a 2≤6908/1000 := by
  have hh : 48916/10000≤K2*K2 ∧ K2*K2≤48917/10000 := by
    apply mul_bounds K2_box K2_box <;> norm_num
  change 6907/1000≤P+(A*0^2+(-K2)^2) ∧ P+(A*0^2+(-K2)^2)≤6908/1000
  unfold P
  constructor <;> linarith only [A_box.1,A_box.2,hh.1,hh.2]

theorem a3_eq : a 3=a 1 := by
  change P+(A*KC^2+(-K1)^2)=P+(A*(-KC)^2+(-K1)^2)
  rw [neg_sq KC]

theorem a_bound (i : Fin 4) : 397/100≤a i ∧ a i≤7 := by
  fin_cases i
  · change 397/100≤a 0 ∧ a 0≤7
    constructor <;> linarith only [a0_box.1,a0_box.2]
  · change 397/100≤a 1 ∧ a 1≤7
    constructor <;> linarith only [a1_box.1,a1_box.2]
  · change 397/100≤a 2 ∧ a 2≤7
    constructor <;> linarith only [a2_box.1,a2_box.2]
  · change 397/100≤a 3 ∧ a 3≤7
    constructor <;> linarith only [a3_eq,a1_box.1,a1_box.2]

theorem normK_bound (i : Fin 4) : 0≤normK i ∧ normK i≤9 := by
  have hh := a_bound i
  unfold a P at hh
  constructor <;> linarith only [hh.1,hh.2,A_box.1,A_box.2]

end KuramotoCore.QuarterKernel.WeakTangent

#print axioms KuramotoCore.QuarterKernel.WeakTangent.normK_bound
#print axioms KuramotoCore.QuarterKernel.WeakTangent.delta_bound
