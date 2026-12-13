import GaugeQuarticAmplitude

noncomputable section
namespace KuramotoCore.Round12.Quartic.Gauge

variable {n : ℕ}

/-- Integer caps on the first and second Fourier amplitudes, using a common denominator. -/
structure Bounds (θ : Phase n) (hi second den : ℤ) : Prop where
  hi_pos : 0<hi
  second_pos : 0<second
  den_pos : 0<den
  first : power θ 1≤((hi:ℝ)/(den:ℝ))^2
  other : power θ 2≤((second:ℝ)/(den:ℝ))^2

variable {θ : Phase n} {hi second den : ℤ}

theorem Bounds.coeff_pos (h : Bounds θ hi second den) (a : ℤ) :
    (0:ℝ)<(coeff hi second den a:ℝ) := by
  apply Int.cast_pos.mpr
  unfold coeff
  split_ifs
  · exact h.hi_pos
  · exact h.second_pos
  · exact h.den_pos

theorem Bounds.factor_pos (h : Bounds θ hi second den) (k : Key) :
    (0:ℝ)<(factor hi second den k:ℝ) := by
  obtain ⟨e,a,b,c,d⟩ := k
  have hd : (0:ℝ)<den := Int.cast_pos.mpr h.den_pos
  cases e <;> simp only [factor,Bool.false_eq_true,↓reduceIte,Int.cast_mul]
  · exact mul_pos (mul_pos (h.coeff_pos a) (h.coeff_pos b))
      (mul_pos (h.coeff_pos c) (h.coeff_pos d))
  · exact mul_pos (mul_pos (h.coeff_pos a) (h.coeff_pos b)) (mul_pos hd hd)

theorem Bounds.phasor_le (h : Bounds θ hi second den) (hn : 0<n)
    (G : Graph n) (a : ℤ) :
    (den:ℝ)*‖phasor θ a‖≤(coeff hi second den a:ℝ) := by
  have hd : (0:ℝ)<den := Int.cast_pos.mpr h.den_pos
  have hp := h.coeff_pos a
  rw [mul_comm,← le_div_iff₀ hd]
  suffices hsq : ‖phasor θ a‖^2≤((coeff hi second den a:ℝ)/(den:ℝ))^2 by
    nlinarith only [hsq,div_pos hp hd]
  unfold coeff
  split_ifs with h1 h2
  · rw [abs_eq_max_neg] at h1
    have ha : a=2*1 ∨ a= -(2*1) := by omega
    rcases ha with rfl|rfl
    · rw [phasor_double]
      exact h.first
    · rw [phasor_neg,phasor_double]
      exact h.first
  · rw [abs_eq_max_neg] at h2
    have ha : a=2*2 ∨ a= -(2*2) := by omega
    rcases ha with rfl|rfl
    · rw [phasor_double]
      exact h.other
    · rw [phasor_neg,phasor_double]
      exact h.other
  · rw [phasor_sq,div_self hd.ne',one_pow]
    exact power_le_one hn G _ _

theorem Bounds.value_le (h : Bounds θ hi second den) (hn : 0<n)
    (G : Graph n) (k : Key) :
    (den:ℝ)^4*|value G θ k|≤(factor hi second den k:ℝ) := by
  obtain ⟨e,a,b,c,d⟩ := k
  have hd : (0:ℝ)<den := Int.cast_pos.mpr h.den_pos
  have hpair (i j : ℤ) : (den:ℝ)^2*(‖phasor θ i‖*‖phasor θ j‖)≤
      (coeff hi second den i:ℝ)*(coeff hi second den j:ℝ) := by
    have ht := mul_le_mul (h.phasor_le hn G i) (h.phasor_le hn G j)
      (by positivity) (h.coeff_pos i).le
    convert ht using 1
    ring
  cases e
  · simp only [factor,Bool.false_eq_true,↓reduceIte,Int.cast_mul]
    refine (mul_le_mul_of_nonneg_left (value_free_bound G θ a b c d)
      (show (0:ℝ)≤(den:ℝ)^4 by positivity)).trans ?_
    have ht := mul_le_mul (hpair a b) (hpair c d) (by positivity)
      (mul_pos (h.coeff_pos a) (h.coeff_pos b)).le
    convert ht using 1
    ring
  · simp only [factor,↓reduceIte,Int.cast_mul]
    refine (mul_le_mul_of_nonneg_left (value_edge_bound hn G θ a b c d)
      (show (0:ℝ)≤(den:ℝ)^4 by positivity)).trans ?_
    have ht := mul_le_mul_of_nonneg_right (hpair a b)
      (show (0:ℝ)≤(den:ℝ)*(den:ℝ) by positivity)
    convert ht using 1
    ring

def scaled (G : Graph n) (θ : Phase n) (hi second den : ℤ) (k : Key) :=
  (den:ℝ)^4*value G θ k/(factor hi second den k:ℝ)

theorem scaled_abs (h : Bounds θ hi second den) (hn : 0<n)
    (G : Graph n) (k : Key) : |scaled G θ hi second den k|≤1 := by
  have hd : (0:ℝ)<den := Int.cast_pos.mpr h.den_pos
  rw [scaled,abs_div,abs_of_pos (h.factor_pos k),div_le_iff₀ (h.factor_pos k),one_mul,
    abs_mul,abs_of_pos (show (0:ℝ)<(den:ℝ)^4 by positivity)]
  exact h.value_le hn G k

theorem scaled_zero (h : Bounds θ hi second den) (hn : 0<n)
    (G : Graph n) : scaled G θ hi second den (false,0,0,0,0)=1 := by
  rw [scaled,value_const hn,div_eq_iff (h.factor_pos _).ne']
  norm_num [factor,coeff]
  ring

end KuramotoCore.Round12.Quartic.Gauge
end

#print axioms KuramotoCore.Round12.Quartic.Gauge.scaled_abs
#print axioms KuramotoCore.Round12.Quartic.Gauge.scaled_zero
