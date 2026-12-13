import RootMassData2

namespace KuramotoCore.QuarterKernel.RootMass2
open RootAlgebraicIntervals

theorem remainder_margin (q : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (i v w : Fin 4) (hvw : v≤w) (hn : v≠2 ∨ w≠2 ∨ i=2) :
    (1/2000:ℝ)≤remainderPositive q i v w := by
  fin_cases i <;> fin_cases v <;> fin_cases w
  · change (1/2000:ℝ)≤e3314 q
    have h := (h3314 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e3348 q
    have h := (h3348 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e3379 q
    have h := (h3379 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e3415 q
    have h := (h3415 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((1:Fin 4)≤0)) hvw)
  · change (1/2000:ℝ)≤e3435 q
    have h := (h3435 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e3465 q
    have h := (h3465 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e3499 q
    have h := (h3499 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤0)) hvw)
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤1)) hvw)
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≠2 ∨ (2:Fin 4)≠2 ∨ (0:Fin 4)=2)) hn)
  · change (1/2000:ℝ)≤e3547 q
    have h := (h3547 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤0)) hvw)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤1)) hvw)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤2)) hvw)
  · change (1/2000:ℝ)≤e3569 q
    have h := (h3569 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e3593 q
    have h := (h3593 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e3626 q
    have h := (h3626 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e3658 q
    have h := (h3658 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e3693 q
    have h := (h3693 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((1:Fin 4)≤0)) hvw)
  · change (1/2000:ℝ)≤e3712 q
    have h := (h3712 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e3741 q
    have h := (h3741 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e3773 q
    have h := (h3773 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤0)) hvw)
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤1)) hvw)
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≠2 ∨ (2:Fin 4)≠2 ∨ (1:Fin 4)=2)) hn)
  · change (1/2000:ℝ)≤e3822 q
    have h := (h3822 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤0)) hvw)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤1)) hvw)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤2)) hvw)
  · change (1/2000:ℝ)≤e3843 q
    have h := (h3843 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e3872 q
    have h := (h3872 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e3904 q
    have h := (h3904 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e3943 q
    have h := (h3943 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e3981 q
    have h := (h3981 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((1:Fin 4)≤0)) hvw)
  · change (1/2000:ℝ)≤e4000 q
    have h := (h4000 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e4033 q
    have h := (h4033 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e4065 q
    have h := (h4065 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤0)) hvw)
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤1)) hvw)
  · change (1/2000:ℝ)≤e4091 q
    have h := (h4091 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e4130 q
    have h := (h4130 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤0)) hvw)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤1)) hvw)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤2)) hvw)
  · change (1/2000:ℝ)≤e4155 q
    have h := (h4155 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e4177 q
    have h := (h4177 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e4205 q
    have h := (h4205 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e4235 q
    have h := (h4235 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e4268 q
    have h := (h4268 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((1:Fin 4)≤0)) hvw)
  · change (1/2000:ℝ)≤e4283 q
    have h := (h4283 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e4308 q
    have h := (h4308 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e4336 q
    have h := (h4336 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤0)) hvw)
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤1)) hvw)
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≠2 ∨ (2:Fin 4)≠2 ∨ (3:Fin 4)=2)) hn)
  · change (1/2000:ℝ)≤e4385 q
    have h := (h4385 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤0)) hvw)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤1)) hvw)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤2)) hvw)
  · change (1/2000:ℝ)≤e4406 q
    have h := (h4406 q hq).1
    linarith only [h]

theorem remainder_diag_pos (q : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (i v : Fin 4) (hv : v≠2) : 0<remainderPositive q i v v :=
  lt_of_lt_of_le (by norm_num) (remainder_margin q hq i v v le_rfl (Or.inl hv))

theorem remainder_zero_pos (q : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) :
    0<remainderPositive q 2 2 2 :=
  lt_of_lt_of_le (by norm_num)
    (remainder_margin q hq 2 2 2 le_rfl (Or.inr (Or.inr rfl)))

theorem critical_beta_margin (q : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) (i : Fin 4) :
    (4:ℝ)≤beta q 2 i := by
  fin_cases i
  · change (4:ℝ)≤e3205 q
    have h := (h3205 q hq).1
    linarith only [h]
  · change (4:ℝ)≤e3208 q
    have h := (h3208 q hq).1
    linarith only [h]
  · change (4:ℝ)≤e3214 q
    norm_num [e3214]
  · change (4:ℝ)≤e3217 q
    have h := (h3217 q hq).1
    linarith only [h]

end KuramotoCore.QuarterKernel.RootMass2
#print axioms KuramotoCore.QuarterKernel.RootMass2.remainder_margin
#print axioms KuramotoCore.QuarterKernel.RootMass2.remainder_diag_pos
#print axioms KuramotoCore.QuarterKernel.RootMass2.remainder_zero_pos
#print axioms KuramotoCore.QuarterKernel.RootMass2.critical_beta_margin
