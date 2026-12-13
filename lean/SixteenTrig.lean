import KuramotoCore
import Mathlib.Tactic

namespace KuramotoCore.Circulant16

noncomputable def angle16 (a : Fin 16) : ℝ := Real.pi/8 * (a.val : ℝ)
noncomputable def c1 : ℝ := Real.cos (Real.pi/8)
noncomputable def c2 : ℝ := Real.cos (Real.pi/4)
noncomputable def c3 : ℝ := Real.sin (Real.pi/8)

private theorem sqrt_two_bounds :
    (14142/10000 : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ (14143/10000 : ℝ) := by
  have h0 := Real.sqrt_nonneg (2 : ℝ)
  have h2 : (Real.sqrt (2 : ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith

theorem c1_lower : (4619/5000 : ℝ) ≤ c1 := by
  rw [c1, Real.cos_pi_div_eight]
  have hl := sqrt_two_bounds.1
  have h0 := Real.sqrt_nonneg (2 + Real.sqrt 2)
  have he : (Real.sqrt (2 + Real.sqrt 2))^2 = 2 + Real.sqrt 2 :=
    Real.sq_sqrt (by positivity)
  nlinarith

theorem c2_lower : (7071/10000 : ℝ) ≤ c2 := by
  rw [c2, Real.cos_pi_div_four]
  linarith [sqrt_two_bounds.1]

theorem c3_bounds : (1913/5000 : ℝ) ≤ c3 ∧ c3 ≤ (3827/10000 : ℝ) := by
  rw [c3, Real.sin_pi_div_eight]
  have hl := sqrt_two_bounds.1
  have hu := sqrt_two_bounds.2
  have h0 := Real.sqrt_nonneg (2 - Real.sqrt 2)
  have he : (Real.sqrt (2 - Real.sqrt 2))^2 = 2 - Real.sqrt 2 :=
    Real.sq_sqrt (by linarith)
  constructor <;> nlinarith

theorem quotient_fifth_lower : (-34443/100000 : ℝ) ≤ -(9/10 : ℝ)*c3 := by
  linarith [c3_bounds.2]

theorem c1_pos : 0 < c1 := by linarith [c1_lower]
theorem c2_pos : 0 < c2 := by linarith [c2_lower]
theorem c3_pos : 0 < c3 := by linarith [c3_bounds.1]

noncomputable def cos16 : Fin 16 → ℝ :=
  ![1,c1,c2,c3,0,-c3,-c2,-c1,-1,-c1,-c2,-c3,0,c3,c2,c1]

noncomputable def sin16 : Fin 16 → ℝ :=
  ![0,c3,c2,c1,1,c1,c2,c3,0,-c3,-c2,-c1,-1,-c1,-c2,-c3]

theorem angle16_sub_mod (a b : Fin 16) :
    angle16 (a-b) = angle16 a - angle16 b + (if b ≤ a then 0 else 2*Real.pi) := by
  have hh := Fin.intCast_val_sub_eq_sub_add_ite a b
  by_cases hab : b ≤ a
  · simp only [if_pos hab, add_zero] at hh
    have hr : ((a-b).val : ℝ) = (a.val : ℝ) - (b.val : ℝ) := by
      rw [Fin.sub_val_of_le hab, Nat.cast_sub (show b.val ≤ a.val from hab)]
    simp only [angle16, hr, if_pos hab, add_zero]
    ring
  · simp only [if_neg hab] at hh
    have hr : ((a-b).val : ℝ) = (a.val : ℝ) - (b.val : ℝ) + 16 := by exact_mod_cast hh
    simp only [angle16, hr, if_neg hab]
    ring

theorem cos_angle16_sub_mod (a b : Fin 16) :
    Real.cos (angle16 a - angle16 b) = Real.cos (angle16 (a-b)) := by
  rw [angle16_sub_mod]
  split_ifs <;> simp [Real.cos_add_two_pi]

theorem sin_angle16_sub_mod (a b : Fin 16) :
    Real.sin (angle16 a - angle16 b) = Real.sin (angle16 (a-b)) := by
  rw [angle16_sub_mod]
  split_ifs <;> simp [Real.sin_add_two_pi]

private noncomputable def lifted16 : Fin 16 → ℝ :=
  ![0, Real.pi/8, Real.pi/4, Real.pi/2-Real.pi/8,
    Real.pi/2, Real.pi/8+Real.pi/2, Real.pi/4+Real.pi/2, Real.pi-Real.pi/8,
    Real.pi, Real.pi/8+Real.pi, Real.pi/4+Real.pi, (Real.pi/2-Real.pi/8)+Real.pi,
    Real.pi/2+Real.pi, (Real.pi/8+Real.pi/2)+Real.pi,
    2*Real.pi-Real.pi/4, 2*Real.pi-Real.pi/8]

private theorem angle16_eq_lifted (a : Fin 16) : angle16 a = lifted16 a := by
  fin_cases a <;> norm_num [angle16, lifted16] <;> ring

theorem cos_angle16 (a : Fin 16) : Real.cos (angle16 a) = cos16 a := by
  rw [angle16_eq_lifted]
  fin_cases a <;> norm_num [lifted16, cos16, c1, c2, c3,
    Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub]

theorem sin_angle16 (a : Fin 16) : Real.sin (angle16 a) = sin16 a := by
  rw [angle16_eq_lifted]
  fin_cases a <;> norm_num [lifted16, sin16, c1, c2, c3,
    Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub]

theorem cos_angle16_sub (a b : Fin 16) :
    Real.cos (angle16 a-angle16 b) = cos16 (a-b) := by
  rw [cos_angle16_sub_mod, cos_angle16]

theorem sin_angle16_sub (a b : Fin 16) :
    Real.sin (angle16 a-angle16 b) = sin16 (a-b) := by
  rw [sin_angle16_sub_mod, sin_angle16]

theorem cos16_neg (a : Fin 16) : cos16 (-a) = cos16 a := by
  have hh := cos_angle16_sub (0 : Fin 16) a
  have h0 : angle16 0 = 0 := by norm_num [angle16]
  rw [h0, zero_sub, Real.cos_neg, cos_angle16, zero_sub] at hh
  exact hh.symm

theorem sin16_neg (a : Fin 16) : sin16 (-a) = -sin16 a := by
  have hh := sin_angle16_sub (0 : Fin 16) a
  have h0 : angle16 0 = 0 := by norm_num [angle16]
  rw [h0, zero_sub, Real.sin_neg, sin_angle16, zero_sub] at hh
  exact hh.symm

#print axioms c1_lower
#print axioms c2_lower
#print axioms c3_bounds
#print axioms quotient_fifth_lower
#print axioms cos_angle16_sub_mod
#print axioms sin_angle16_sub_mod
#print axioms cos_angle16
#print axioms sin_angle16
#print axioms cos_angle16_sub
#print axioms sin_angle16_sub
#print axioms cos16_neg
#print axioms sin16_neg

end KuramotoCore.Circulant16
