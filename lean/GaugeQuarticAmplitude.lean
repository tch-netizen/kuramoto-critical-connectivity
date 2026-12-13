import GaugeQuarticNormalize
import QuarticPower
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

noncomputable section
namespace KuramotoCore.Round12.Quartic.Gauge

variable {n : ℕ}

def phasor (θ : Phase n) (a : ℤ) : ℂ :=
  ⟨av (fun z=>Real.cos (tone θ a z)),av (fun z=>Real.sin (tone θ a z))⟩

def phaseArg (θ : Phase n) (a : ℤ) := Complex.arg (phasor θ a)

theorem av_tone_cos (θ : Phase n) (a : ℤ) (b : ℝ) :
    av (fun z=>Real.cos (tone θ a z+b))=
    ‖phasor θ a‖*Real.cos (phaseArg θ a+b) := by
  simp only [Real.cos_add,av_sub,av_mul',phaseArg]
  rw [mul_sub,← mul_assoc,← mul_assoc,Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
  rfl

theorem phasor_sq (θ : Phase n) (a : ℤ) :
    ‖phasor θ a‖^2=power (tone θ a) 1 := by
  rw [Complex.sq_norm]
  simp only [Complex.normSq_apply,phasor,power,Int.cast_one,one_mul,pow_two]

theorem phasor_neg (θ : Phase n) (a : ℤ) :
    ‖phasor θ (-a)‖=‖phasor θ a‖ := by
  have hneg (z : Fin n) : tone θ (-a) z= -tone θ a z := by
    unfold tone
    push_cast
    ring
  have he : av (fun z => -Real.sin (tone θ a z))= -av (fun z => Real.sin (tone θ a z)) := by
    simpa only [neg_one_mul] using av_mul (-1) (fun z=>Real.sin (tone θ a z))
  have hs : ‖phasor θ (-a)‖^2=‖phasor θ a‖^2 := by
    simp only [phasor_sq,power,Int.cast_one,one_mul,hneg,Real.cos_neg,Real.sin_neg,he,neg_sq]
  nlinarith only [hs,norm_nonneg (phasor θ a),norm_nonneg (phasor θ (-a))]

theorem phasor_double (θ : Phase n) (a : ℤ) :
    ‖phasor θ (2*a)‖^2=power θ a := by
  have he (z : Fin n) : tone θ (2*a) z=a*θ z := by
    unfold tone
    push_cast
    ring
  simp only [phasor_sq,power,Int.cast_one,one_mul,he]

theorem av_tone_pair (θ : Phase n) (a b : ℤ) (c : ℝ) :
    (av fun z=>av fun w=>Real.cos (tone θ a z+tone θ b w+c))=
      ‖phasor θ a‖*‖phasor θ b‖*Real.cos (phaseArg θ a+phaseArg θ b+c) := by
  have h (z : Fin n) :
      (av fun w=>Real.cos (tone θ a z+tone θ b w+c))=
      ‖phasor θ b‖*Real.cos (tone θ a z+(phaseArg θ b+c)) := by
    rw [show tone θ a z+(phaseArg θ b+c)=phaseArg θ b+(tone θ a z+c) by ring,
      ←av_tone_cos]
    apply av_congr
    intro w
    congr 1
    ring
  simp_rw [h]
  rw [av_mul,av_tone_cos,add_assoc]
  ring

theorem waves_pair_formula (G : Graph n) (θ : Phase n) (e : Bool) (a b c d : ℤ) :
    value G θ (e,a,b,c,d)=
      ‖phasor θ a‖*‖phasor θ b‖*
      av (fun x=>av fun y=>wt G e x y*
        Real.cos (tone θ c x+tone θ d y+(phaseArg θ a+phaseArg θ b))) := by
  rw [value_as_waves,←av_mul]
  apply av_congr
  intro x
  rw [←av_mul]
  apply av_congr
  intro y
  have ht (z w : Fin n) :
      tone θ a z+tone θ b w+tone θ c x+tone θ d y=
      tone θ a z+tone θ b w+(tone θ c x+tone θ d y) := by ring
  simp_rw [ht]
  rw [av_tone_pair,add_comm (phaseArg θ a+phaseArg θ b)]
  ring

theorem value_free_bound (G : Graph n) (θ : Phase n) (a b c d : ℤ) :
    |value G θ (false,a,b,c,d)|≤
      ‖phasor θ a‖*‖phasor θ b‖*(‖phasor θ c‖*‖phasor θ d‖) := by
  rw [waves_pair_formula]
  simp only [wt,Bool.false_eq_true,↓reduceIte,one_mul]
  rw [av_tone_pair,abs_mul,abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    abs_mul,abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
    (Real.abs_cos_le_one _)) (by positivity)

theorem value_edge_bound (hn : 0<n) (G : Graph n) (θ : Phase n) (a b c d : ℤ) :
    |value G θ (true,a,b,c,d)|≤‖phasor θ a‖*‖phasor θ b‖ := by
  rw [waves_pair_formula,abs_mul,abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  apply mul_le_of_le_one_right (by positivity)
  refine av_abs hn (fun x=>av_abs hn (fun y=>?_))
  rw [abs_mul]
  exact mul_le_one₀ (wt_abs _ _ _ _) (abs_nonneg _) (Real.abs_cos_le_one _)

end KuramotoCore.Round12.Quartic.Gauge
end

#print axioms KuramotoCore.Round12.Quartic.Gauge.value_free_bound
#print axioms KuramotoCore.Round12.Quartic.Gauge.value_edge_bound
