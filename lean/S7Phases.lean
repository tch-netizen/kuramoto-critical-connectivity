import CanaleDefs

namespace KuramotoCore.S7Physical

noncomputable def stereoCos (t : ℝ) : ℝ := (1-t^2)/(1+t^2)
noncomputable def stereoSin (t : ℝ) : ℝ := 2*t/(1+t^2)

theorem cos_double_arctan (t : ℝ) : Real.cos (2*Real.arctan t)=stereoCos t := by
  rw [Real.cos_two_mul, Real.cos_sq_arctan]
  unfold stereoCos
  field_simp
  ring

theorem sin_double_arctan (t : ℝ) : Real.sin (2*Real.arctan t)=stereoSin t := by
  have hs : Real.sin (Real.arctan t)=t*Real.cos (Real.arctan t) := by
    rw [Real.sin_arctan, Real.cos_arctan]
    ring
  rw [Real.sin_two_mul, hs]
  calc
    2*(t*Real.cos (Real.arctan t))*Real.cos (Real.arctan t) =
        2*t*(Real.cos (Real.arctan t))^2 := by ring
    _ = stereoSin t := by rw [Real.cos_sq_arctan]; unfold stereoSin; ring

noncomputable def a : ℝ := 1/20000000
noncomputable def b : ℝ := 699139067/10000000000000000

noncomputable def phase : Phase 7 :=
  ![-(2*Real.arctan a), 2*Real.arctan a,
    Real.pi/2-2*Real.arctan b, Real.pi/2+2*Real.arctan b,
    Real.pi-2*Real.arctan a, Real.pi+2*Real.arctan a, 3*Real.pi/2]

theorem phase_cos (i : Fin 7) : Real.cos (phase i)=
    (![stereoCos a,stereoCos a,stereoSin b,-stereoSin b,-stereoCos a,-stereoCos a,0] :
      Fin 7→ℝ) i := by
  have hp : 3*Real.pi/2=Real.pi+Real.pi/2 := by ring
  fin_cases i <;> simp [phase, hp, Real.cos_add, Real.cos_sub, cos_double_arctan,
    sin_double_arctan]

theorem phase_sin (i : Fin 7) : Real.sin (phase i)=
    (![-stereoSin a,stereoSin a,stereoCos b,stereoCos b,stereoSin a,-stereoSin a,-1] :
      Fin 7→ℝ) i := by
  have hp : 3*Real.pi/2=Real.pi+Real.pi/2 := by ring
  fin_cases i <;> simp [phase, hp, Real.sin_add, Real.sin_sub, cos_double_arctan,
    sin_double_arctan]

end KuramotoCore.S7Physical

#print axioms KuramotoCore.S7Physical.phase_cos
#print axioms KuramotoCore.S7Physical.phase_sin
