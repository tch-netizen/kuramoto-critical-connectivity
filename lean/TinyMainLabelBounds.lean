import TinyMainPairBounds
import QuarterSupport

noncomputable section

namespace KuramotoCore.Round12.TinyTrial

def adjacent (a b : Fin 4) : Prop := a.val%2 ≠ b.val%2

instance adjacentDecidable (a b : Fin 4) : Decidable (adjacent a b) :=
  inferInstanceAs (Decidable (a.val%2 ≠ b.val%2))

def labelCost (a b : Fin 4) (x y : ℝ) : ℝ :=
  (QuarterSupport.pairCos a b*Real.cos (x-y)-QuarterSupport.pairSin a b*Real.sin (x-y))*
      QuarterTrial.pairSquare a b x y 1+
    2*(QuarterTrial.multiplier x-QuarterTrial.multiplier y)*
      (QuarterSupport.pairSin a b*Real.cos (x-y)+QuarterSupport.pairCos a b*Real.sin (x-y))

set_option maxHeartbeats 1000000 in
theorem labelCost_upper (a b : Fin 4) (x y : ℝ)
    (hx : |x| ≤ 1/50) (hy : |y| ≤ 1/50) :
    labelCost a b x y ≤
      (if a=b then 3*(x-y)^2 else if adjacent a b then -2*(x-y)^2 else -3)+
        (1/50)*(x^2+y^2) := by
  classical
  have hS := same_corrected_pair_upper 0 x y hx hy
  have hA := adjacent_corrected_pair_upper 0 x y hx hy
  have hR := adjacent_corrected_pair_upper 0 y x hy hx
  have hO := opposite_corrected_pair_upper 0 x y hx hy
  norm_num [QuarterTrial.pairSquare,QuarterTrial.trialRe,QuarterTrial.trialIm,
    QuarterTrial.cornerRe,QuarterTrial.cornerIm,QuarterTrial.correction,Fin.add_def] at hS hA hR hO
  rw [show y-x=-(x-y) by ring,Real.sin_neg,Real.cos_neg] at hR
  fin_cases a <;> fin_cases b <;>
    norm_num [labelCost,adjacent,QuarterSupport.pairCos,QuarterSupport.pairSin,
      QuarterSupport.quarterCos,QuarterSupport.quarterSin,QuarterTrial.pairSquare,
      QuarterTrial.trialRe,QuarterTrial.trialIm,QuarterTrial.cornerRe,QuarterTrial.cornerIm,
      QuarterTrial.correction] <;>
    nlinarith only [hS,hA,hR,hO,sq_nonneg x,sq_nonneg y]

theorem pair_trig_of_lifts {n : ℕ} (θ : Phase n) (α : ℝ)
    (j : Fin n → Fin 4) (m : Fin n → ℤ) (t : Phase n)
    (hθ : ∀ a, θ a=α+QuarterSupport.angle (j a)+t a+(2*Real.pi)*(m a:ℝ))
    (a b : Fin n) :
    Real.cos (θ a-θ b)=QuarterSupport.pairCos (j a) (j b)*Real.cos (t a-t b)-
      QuarterSupport.pairSin (j a) (j b)*Real.sin (t a-t b) ∧
    Real.sin (θ a-θ b)=QuarterSupport.pairSin (j a) (j b)*Real.cos (t a-t b)+
      QuarterSupport.pairCos (j a) (j b)*Real.sin (t a-t b) := by
  have he : θ a-θ b=(QuarterSupport.angle (j a)-QuarterSupport.angle (j b))+(t a-t b)+
      ((m a-m b:ℤ):ℝ)*(2*Real.pi) := by rw [hθ a,hθ b]; push_cast; ring
  rw [he,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi,
    Real.cos_add,Real.sin_add,Real.cos_sub,Real.sin_sub]
  simp only [(QuarterSupport.angle_trig _).1,(QuarterSupport.angle_trig _).2,
    QuarterSupport.pairCos,QuarterSupport.pairSin,and_self]

theorem actual_corrected_pair_upper {n : ℕ} (θ : Phase n) (α : ℝ)
    (j : Fin n → Fin 4) (m : Fin n → ℤ) (t : Phase n)
    (hθ : ∀ a, θ a=α+QuarterSupport.angle (j a)+t a+(2*Real.pi)*(m a:ℝ))
    (a b : Fin n) (ha : |t a| ≤ 1/50) (hb : |t b| ≤ 1/50) :
    Real.cos (θ a-θ b)*QuarterTrial.pairSquare (j a) (j b) (t a) (t b) 1+
      2*(QuarterTrial.multiplier (t a)-QuarterTrial.multiplier (t b))*Real.sin (θ a-θ b) ≤
      (if j a=j b then 3*(t a-t b)^2 else
        if adjacent (j a) (j b) then -2*(t a-t b)^2 else -3)+
        (1/50)*((t a)^2+(t b)^2) := by
  obtain ⟨hc,hs⟩ := pair_trig_of_lifts θ α j m t hθ a b
  rw [hc,hs]
  exact labelCost_upper (j a) (j b) (t a) (t b) ha hb

theorem adjacent_symm (a b : Fin 4) : adjacent a b ↔ adjacent b a := ne_comm

theorem not_same_not_adjacent_iff (a b : Fin 4) : (a≠b ∧ ¬adjacent a b) ↔ b=a+2 := by
  fin_cases a <;> fin_cases b <;> decide

end KuramotoCore.Round12.TinyTrial

end

#print axioms KuramotoCore.Round12.TinyTrial.actual_corrected_pair_upper
