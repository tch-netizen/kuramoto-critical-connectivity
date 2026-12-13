import RootMassData0

namespace KuramotoCore.QuarterKernel.RootMass0
open RootAlgebraicIntervals

theorem remainder_margin (q : ℝ)
    (hq : (6505691669/10000000000:ℝ)≤q ∧ q≤650569167/1000000000)
    (i v w : Fin 4) (hvw : v≤w) (hn : v≠2 ∨ w≠2 ∨ i=3) :
    (1/2000:ℝ)≤remainderPositive q i v w := by
  fin_cases i <;> fin_cases v <;> fin_cases w
  · change (1/2000:ℝ)≤e519 q
    have h := (h519 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e550 q
    have h := (h550 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e583 q
    have h := (h583 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e619 q
    have h := (h619 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((1:Fin 4)≤0)) hvw)
  · change (1/2000:ℝ)≤e636 q
    have h := (h636 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e664 q
    have h := (h664 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e695 q
    have h := (h695 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤0)) hvw)
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤1)) hvw)
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≠2 ∨ (2:Fin 4)≠2 ∨ (0:Fin 4)=3)) hn)
  · change (1/2000:ℝ)≤e747 q
    have h := (h747 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤0)) hvw)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤1)) hvw)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤2)) hvw)
  · change (1/2000:ℝ)≤e769 q
    have h := (h769 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e795 q
    have h := (h795 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e832 q
    have h := (h832 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e862 q
    have h := (h862 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e897 q
    have h := (h897 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((1:Fin 4)≤0)) hvw)
  · change (1/2000:ℝ)≤e918 q
    have h := (h918 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e947 q
    have h := (h947 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e981 q
    have h := (h981 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤0)) hvw)
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤1)) hvw)
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≠2 ∨ (2:Fin 4)≠2 ∨ (1:Fin 4)=3)) hn)
  · change (1/2000:ℝ)≤e1026 q
    have h := (h1026 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤0)) hvw)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤1)) hvw)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤2)) hvw)
  · change (1/2000:ℝ)≤e1047 q
    have h := (h1047 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e1070 q
    have h := (h1070 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e1104 q
    have h := (h1104 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e1135 q
    have h := (h1135 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e1169 q
    have h := (h1169 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((1:Fin 4)≤0)) hvw)
  · change (1/2000:ℝ)≤e1190 q
    have h := (h1190 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e1221 q
    have h := (h1221 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e1255 q
    have h := (h1255 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤0)) hvw)
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤1)) hvw)
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≠2 ∨ (2:Fin 4)≠2 ∨ (2:Fin 4)=3)) hn)
  · change (1/2000:ℝ)≤e1304 q
    have h := (h1304 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤0)) hvw)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤1)) hvw)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤2)) hvw)
  · change (1/2000:ℝ)≤e1325 q
    have h := (h1325 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e1353 q
    have h := (h1353 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e1390 q
    have h := (h1390 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e1431 q
    have h := (h1431 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e1469 q
    have h := (h1469 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((1:Fin 4)≤0)) hvw)
  · change (1/2000:ℝ)≤e1493 q
    have h := (h1493 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e1531 q
    have h := (h1531 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e1568 q
    have h := (h1568 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤0)) hvw)
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤1)) hvw)
  · change (1/2000:ℝ)≤e1594 q
    have h := (h1594 q hq).1
    linarith only [h]
  · change (1/2000:ℝ)≤e1633 q
    have h := (h1633 q hq).1
    linarith only [h]
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤0)) hvw)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤1)) hvw)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤2)) hvw)
  · change (1/2000:ℝ)≤e1657 q
    have h := (h1657 q hq).1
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
  · change (4:ℝ)≤e308 q
    have h := (h308 q hq).1
    linarith only [h]
  · change (4:ℝ)≤e313 q
    have h := (h313 q hq).1
    linarith only [h]
  · change (4:ℝ)≤e319 q
    have h := (h319 q hq).1
    linarith only [h]
  · change (4:ℝ)≤e325 q
    norm_num [e325]

end KuramotoCore.QuarterKernel.RootMass0
#print axioms KuramotoCore.QuarterKernel.RootMass0.remainder_margin
#print axioms KuramotoCore.QuarterKernel.RootMass0.remainder_diag_pos
#print axioms KuramotoCore.QuarterKernel.RootMass0.remainder_zero_pos
#print axioms KuramotoCore.QuarterKernel.RootMass0.critical_beta_margin
