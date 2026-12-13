import QuarterOffsets
import PrincipalHarmonicCubic

open scoped BigOperators

namespace KuramotoCore.Round12.QuarterOffsets

theorem cos_difference_le (x y : ℝ) : |Real.cos x-Real.cos y| ≤ |x-y| := by
  rw [Real.cos_sub_cos,abs_mul,abs_mul]
  have hs := Real.abs_sin_le_abs (x := (x-y)/2)
  have ha := Real.abs_sin_le_one ((x+y)/2)
  norm_num
  calc
    _ ≤ (2*1)*|(x-y)/2| :=
      mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hs
        (abs_nonneg _) (by norm_num)
    _ = _ := by
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      ring

theorem quarter_indicator_fourier (a j : Fin 4) :
    (if a=j then (4:ℝ) else 0) = 1+
      2*Real.cos (QuarterSupport.angle a-QuarterSupport.angle j)+
      Real.cos (2*(QuarterSupport.angle a-QuarterSupport.angle j)) := by
  rw [Real.cos_two_mul,Real.cos_sub]
  simp only [(QuarterSupport.angle_trig _).1,(QuarterSupport.angle_trig _).2]
  fin_cases a <;> fin_cases j <;>
    norm_num [QuarterSupport.quarterCos,QuarterSupport.quarterSin]

theorem quarter_indicator_approx (a j : Fin 4) (u : ℝ) :
    |(if a=j then (4:ℝ) else 0)-
      (1+2*Real.cos (QuarterSupport.angle a-QuarterSupport.angle j+u)+
        Real.cos (2*(QuarterSupport.angle a-QuarterSupport.angle j+u)))| ≤ 4*|u| := by
  rw [quarter_indicator_fourier]
  let v := QuarterSupport.angle a-QuarterSupport.angle j
  have h1 : |Real.cos v-Real.cos (v+u)| ≤ |u| := by
    simpa only [show v-(v+u) = -u by ring,abs_neg] using cos_difference_le v (v+u)
  have h2 : |Real.cos (2*v)-Real.cos (2*(v+u))| ≤ 2*|u| := by
    have he := cos_difference_le (2*v) (2*(v+u))
    simpa only [show 2*v-2*(v+u) = -(2*u) by ring,abs_neg,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2)] using he
  change |1+2*Real.cos v+Real.cos (2*v)-
    (1+2*Real.cos (v+u)+Real.cos (2*(v+u)))| ≤ _
  have he : 1+2*Real.cos v+Real.cos (2*v)-
      (1+2*Real.cos (v+u)+Real.cos (2*(v+u))) =
      2*(Real.cos v-Real.cos (v+u))+(Real.cos (2*v)-Real.cos (2*(v+u))) := by ring
  rw [he]
  calc
    _ ≤ |2*(Real.cos v-Real.cos (v+u))|+|Real.cos (2*v)-Real.cos (2*(v+u))| :=
      abs_add _ _
    _ ≤ 2*|u|+2*|u| := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
    _ = _ := by ring

theorem abs_cosOrder_sub_le {n : ℕ} (θ : Phase n) (α : ℝ) :
    |cosOrder (fun a => θ a-α)| ≤ Real.sqrt (orderNormSq θ) := by
  have hs : (cosOrder (fun a => θ a-α))^2 ≤ orderNormSq (fun a => θ a-α) := by
    unfold orderNormSq
    nlinarith [sq_nonneg (sinOrder (fun a => θ a-α))]
  have he := Real.sqrt_le_sqrt hs
  simpa only [Real.sqrt_sq_eq_abs,orderNormSq_sub_const] using he

theorem group_card_error {n : ℕ} (θ : Phase n) (α : ℝ)
    (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a, θ a = α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (l : Fin 4) :
    |4*((Finset.univ.filter (fun a => j a=l)).card : ℝ)-(n : ℝ)| ≤
      2*Real.sqrt (orderNormSq θ)+Real.sqrt (orderNormSq (fun a => 2*θ a))+
        4*(∑ a, |u a|) := by
  classical
  let β := α+QuarterSupport.angle l
  have hc (a : Fin n) :
      Real.cos (θ a-β) = Real.cos (QuarterSupport.angle (j a)-QuarterSupport.angle l+u a) := by
    have he : θ a-β = QuarterSupport.angle (j a)-QuarterSupport.angle l+u a+
        (m a : ℝ)*(2*Real.pi) := by rw [hθ a]; dsimp [β]; ring
    rw [he,Real.cos_add_int_mul_two_pi]
  have hc2 (a : Fin n) :
      Real.cos (2*θ a-2*β) = Real.cos (2*(QuarterSupport.angle (j a)-QuarterSupport.angle l+u a)) := by
    have he : 2*θ a-2*β = 2*(QuarterSupport.angle (j a)-QuarterSupport.angle l+u a)+
        (2*m a : ℤ)*(2*Real.pi) := by rw [hθ a]; dsimp [β]; push_cast; ring
    rw [he,Real.cos_add_int_mul_two_pi]
  let E := fun a => (if j a=l then (4:ℝ) else 0)-(1+2*Real.cos (θ a-β)+Real.cos (2*θ a-2*β))
  have hE (a : Fin n) : |E a| ≤ 4*|u a| := by
    dsimp [E]
    rw [hc a,hc2 a]
    exact quarter_indicator_approx (j a) l (u a)
  have hsum : |∑ a, E a| ≤ 4*(∑ a, |u a|) := by
    calc
      _ ≤ ∑ a, |E a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, 4*|u a| := Finset.sum_le_sum (fun a _ => hE a)
      _ = _ := by rw [Finset.mul_sum]
  have he : (∑ a, E a) =
      4*((Finset.univ.filter (fun a => j a=l)).card : ℝ)-(n : ℝ)-
        2*cosOrder (fun a => θ a-β)-cosOrder (fun a => 2*θ a-2*β) := by
    dsimp [E]
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
    simp [cosOrder,Finset.sum_ite,Finset.filter_not]
    ring
  have h1 := abs_cosOrder_sub_le θ β
  have h2 := abs_cosOrder_sub_le (fun a => 2*θ a) (2*β)
  have hid : 4*((Finset.univ.filter (fun a => j a=l)).card : ℝ)-(n : ℝ) =
      (∑ a, E a)+2*cosOrder (fun a => θ a-β)+cosOrder (fun a => 2*θ a-2*β) := by linarith
  rw [hid]
  calc
    _ ≤ |∑ a, E a|+|2*cosOrder (fun a => θ a-β)|+|cosOrder (fun a => 2*θ a-2*β)| :=
      (abs_add _ _).trans (add_le_add_right (abs_add _ _) _)
    _ ≤ 4*(∑ a, |u a|)+2*Real.sqrt (orderNormSq θ)+
        Real.sqrt (orderNormSq (fun a => 2*θ a)) := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact add_le_add (add_le_add hsum (mul_le_mul_of_nonneg_left h1 (by norm_num))) h2
    _ = _ := by ring

end KuramotoCore.Round12.QuarterOffsets

#print axioms KuramotoCore.Round12.QuarterOffsets.quarter_indicator_approx
#print axioms KuramotoCore.Round12.QuarterOffsets.group_card_error
