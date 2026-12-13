import WeakTangentPhysicalDefs
import WeakTangentLimits

namespace KuramotoCore.QuarterKernel.WeakTangent

theorem P_limits : 2 ≤ P ∧ P ≤ 3 := by
  unfold P
  constructor <;> linarith only [A_box.1,A_box.2]

theorem crossDot_bound (i : Fin 4) : |crossDot i| ≤ 9 := by
  have h₁ : 0 ≤ normK i + normK (i+1) - 2*crossDot i := by
    rw [show normK i + normK (i+1) - 2*crossDot i = jumpK i 1 1 by
      unfold normK crossDot jumpK
      ring]
    unfold jumpK
    have := A_pos
    positivity
  have h₂ : 0 ≤ normK i + normK (i+1) + 2*crossDot i := by
    rw [show normK i + normK (i+1) + 2*crossDot i = jumpK i 1 (-1) by
      unfold normK crossDot jumpK
      ring]
    unfold jumpK
    have := A_pos
    positivity
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,(normK_bound i).2,(normK_bound (i+1)).2]

theorem mix21_bound (i : Fin 4) : |mix21 i| ≤ 30 := by
  rw [abs_le]
  unfold mix21
  obtain ⟨h₁,h₂⟩ := abs_le.mp (crossDot_bound i)
  constructor <;> linarith only [h₁,h₂,(normK_bound i).1,(normK_bound i).2,P_limits.1,P_limits.2]

theorem mix12_bound (i : Fin 4) : |mix12 i| ≤ 30 := by
  rw [abs_le]
  unfold mix12
  obtain ⟨h₁,h₂⟩ := abs_le.mp (crossDot_bound i)
  constructor <;> linarith only [h₁,h₂,(normK_bound (i+1)).1,(normK_bound (i+1)).2,
    P_limits.1,P_limits.2]

theorem pureCube_zero {i : Fin 4} (hi : i ≠ 0) : pureCube i=0 := by
  simp only [pureCube,J,if_neg hi,sub_self]

theorem central_vanish : cubic 0 1 (-1/w) = 0 := by
  unfold cubic
  rw [show (0:Fin 4)+1=1 by decide]
  rw [show J 0=H 0 1 (-1/w)-(P/3+normK 1)/w^3 by simp [J],
    show J 1=P/3+normK 1 by simp [J]]
  ring

theorem central_pure :
    pureCube 0 = mix21 0/w - mix12 0/w^2 := by
  have he := central_vanish
  rw [cubic_expansion,show (0:Fin 4)+1=1 by decide,
      pureCube_zero (by decide : (1:Fin 4) ≠ 0)] at he
  linear_combination he

theorem pureCube_bound (i : Fin 4) : |pureCube i| ≤ 60 := by
  by_cases hi : i=0
  · subst i
    have h : |mix21 0|/w ≤ 30 :=
      (div_le_iff₀ w_pos).mpr (by linarith only [mix21_bound 0,w_box.1])
    have k : |mix12 0|/w^2 ≤ 30 :=
      (div_le_iff₀ (sq_pos_of_pos w_pos)).mpr (by linarith only [mix12_bound 0,w_sq.1])
    rw [central_pure]
    apply (abs_sub _ _).trans
    rw [abs_div,abs_div,abs_of_pos w_pos,abs_of_nonneg (sq_nonneg w)]
    linarith only [h,k]
  · rw [pureCube_zero hi]
    norm_num

theorem J_bound (i : Fin 4) : |J i| ≤ 100 := by
  obtain ⟨hl,hr⟩ := abs_le.mp (pureCube_bound i)
  unfold pureCube at hl hr
  rw [abs_le]
  constructor <;> linarith only [hl,hr,(normK_bound i).1,(normK_bound i).2,P_limits.1,P_limits.2]

theorem central_factor (x y : ℝ) :
    cubic 0 x y = (x+w*y)*(pureCube 0*x^2 + mix12 0/w*x*y) := by
  rw [cubic_expansion,show (0:Fin 4)+1=1 by decide,
      pureCube_zero (by decide : (1:Fin 4) ≠ 0),central_pure]
  have hw := w_pos.ne'
  field_simp
  ring

theorem central_reflect (x y : ℝ) : cubic 3 x y = -cubic 0 y x := by
  have hJ : J 3=J 1 := by
    have he : normK 3=normK 1 := by
      have h := a3_eq
      unfold a at h
      linarith only [h]
    rw [show J 3=P/3+normK 3 by simp [J],show J 1=P/3+normK 1 by simp [J],he]
  have he : jumpK 3 x y = jumpK 0 y x := by
    change A*(KC*x-0*y)^2+(-K1*x-K0*y)^2 =
      A*(0*y- -KC*x)^2+(K0*y- -K1*x)^2
    ring
  unfold cubic H
  rw [show (3:Fin 4)+1=0 by decide, show (0:Fin 4)+1=1 by decide,hJ,he]
  ring

end KuramotoCore.QuarterKernel.WeakTangent

#print axioms KuramotoCore.QuarterKernel.WeakTangent.J_bound
#print axioms KuramotoCore.QuarterKernel.WeakTangent.central_factor
#print axioms KuramotoCore.QuarterKernel.WeakTangent.central_reflect
