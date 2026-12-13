import RootMassData1

namespace KuramotoCore.QuarterKernel.RootMass1
open RootAlgebraicIntervals

theorem remainder_margin (q : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (i v w : Fin 4) (hvw : v≤w) (hn : v≠2 ∨ w≠2 ∨ i=3) :
    (1/2000:ℝ)≤remainderPositive q i v w := by
  fin_cases i <;> fin_cases v <;> fin_cases w
  · change (1/2000:ℝ)≤e1962 q
    have h := (h1962 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e1996 q
    have h := (h1996 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e2025 q
    have h := (h2025 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e2061 q
    have h := (h2061 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((1:Fin 4)≤0)) hvw)
  · change (1/2000:ℝ)≤e2081 q
    have h := (h2081 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e2112 q
    have h := (h2112 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e2146 q
    have h := (h2146 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤0)) hvw)
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤1)) hvw)
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≠2 ∨ (2:Fin 4)≠2 ∨ (0:Fin 4)=3)) hn)
  · change (1/2000:ℝ)≤e2190 q
    have h := (h2190 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤0)) hvw)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤1)) hvw)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤2)) hvw)
  · change (1/2000:ℝ)≤e2212 q
    have h := (h2212 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e2236 q
    have h := (h2236 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e2269 q
    have h := (h2269 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e2288 q
    have h := (h2288 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e2323 q
    have h := (h2323 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((1:Fin 4)≤0)) hvw)
  · change (1/2000:ℝ)≤e2342 q
    have h := (h2342 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e2370 q
    have h := (h2370 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e2402 q
    have h := (h2402 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤0)) hvw)
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤1)) hvw)
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≠2 ∨ (2:Fin 4)≠2 ∨ (1:Fin 4)=3)) hn)
  · change (1/2000:ℝ)≤e2426 q
    have h := (h2426 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤0)) hvw)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤1)) hvw)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤2)) hvw)
  · change (1/2000:ℝ)≤e2447 q
    have h := (h2447 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e2470 q
    have h := (h2470 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e2498 q
    have h := (h2498 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e2526 q
    have h := (h2526 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e2560 q
    have h := (h2560 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((1:Fin 4)≤0)) hvw)
  · change (1/2000:ℝ)≤e2575 q
    have h := (h2575 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e2600 q
    have h := (h2600 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e2628 q
    have h := (h2628 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤0)) hvw)
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤1)) hvw)
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≠2 ∨ (2:Fin 4)≠2 ∨ (2:Fin 4)=3)) hn)
  · change (1/2000:ℝ)≤e2671 q
    have h := (h2671 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤0)) hvw)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤1)) hvw)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤2)) hvw)
  · change (1/2000:ℝ)≤e2692 q
    have h := (h2692 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e2721 q
    have h := (h2721 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e2753 q
    have h := (h2753 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e2792 q
    have h := (h2792 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e2830 q
    have h := (h2830 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((1:Fin 4)≤0)) hvw)
  · change (1/2000:ℝ)≤e2849 q
    have h := (h2849 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e2882 q
    have h := (h2882 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e2914 q
    have h := (h2914 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤0)) hvw)
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤1)) hvw)
  · change (1/2000:ℝ)≤e2939 q
    have h := (h2939 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e2978 q
    have h := (h2978 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤0)) hvw)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤1)) hvw)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤2)) hvw)
  · change (1/2000:ℝ)≤e3003 q
    have h := (h3003 q hq).1
    linarith only [h]

theorem remainder_diag_pos (q : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (i v : Fin 4) (hv : v≠2) : 0<remainderPositive q i v v :=
  lt_of_lt_of_le (by norm_num) (remainder_margin q hq i v v le_rfl (Or.inl hv))

theorem remainder_zero_pos (q : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) :
    0<remainderPositive q 3 2 2 :=
  lt_of_lt_of_le (by norm_num)
    (remainder_margin q hq 3 2 2 le_rfl (Or.inr (Or.inr rfl)))

theorem critical_beta_margin (q : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000) (i : Fin 4) :
    (4:ℝ)≤beta q 2 i := by
  fin_cases i
  · change (4:ℝ)≤e1820 q
    have h := (h1820 q hq).1
    linarith only [h]
  · change (4:ℝ)≤e313 q
    have h := (h313 q hq).1
    linarith only [h]
  · change (4:ℝ)≤e1823 q
    have h := (h1823 q hq).1
    linarith only [h]
  · change (4:ℝ)≤e1829 q
    norm_num [e1829]

end KuramotoCore.QuarterKernel.RootMass1
#print axioms KuramotoCore.QuarterKernel.RootMass1.remainder_margin
#print axioms KuramotoCore.QuarterKernel.RootMass1.remainder_diag_pos
#print axioms KuramotoCore.QuarterKernel.RootMass1.remainder_zero_pos
#print axioms KuramotoCore.QuarterKernel.RootMass1.critical_beta_margin
