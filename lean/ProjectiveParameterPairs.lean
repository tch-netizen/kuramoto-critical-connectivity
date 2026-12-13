import ProjectiveCubicEnvelopes

noncomputable section

namespace KuramotoCore.Round12.Projective

def NumeratorEnvelope (k ca co : ℝ) : Prop :=
  0≤ca ∧ 0≤co ∧ ∀ (j : Fin 4) (a b : ℝ), |a|≤1 → |b|≤1 →
    0≤numerator j j k a b+5*a^2*radical b+5*b^2*radical a ∧
    -ca*a^2*b^2*radical a*radical b≤
      numerator j (j+1) k a b+5*a^2*radical b+5*b^2*radical a ∧
    numerator j (j+2) k a b+5*a^2*radical b+5*b^2*radical a≤
      co*a^2*b^2*radical a*radical b

theorem numeratorEnvelope_zero : NumeratorEnvelope 0 3 4 := by
  refine ⟨by norm_num,by norm_num,?_⟩
  intro j a b ha hb
  exact ⟨same_shifted_numerator_nonneg j a b ha hb,
    adjacent_shifted_numerator_lower j a b ha hb,opposite_shifted_numerator_upper j a b ha hb⟩

theorem numeratorEnvelope_half : NumeratorEnvelope (-(1/2)) 5 5 := by
  refine ⟨by norm_num,by norm_num,?_⟩
  intro j a b ha hb
  refine ⟨cubic_same_shifted_numerator j (1/2) a b (by norm_num) (by norm_num) ha hb,
    cubic_adjacent_shifted_numerator j (1/2) 5 a b (by norm_num) (by norm_num) (by norm_num) ha hb ?_,
    cubic_opposite_shifted_numerator j (1/2) 5 a b (by norm_num) (by norm_num) ha hb ?_⟩
  · exact KuramotoRound4CubicPair.mh_adj_square_nonneg |a| |b| (abs_nonneg a) ha (abs_nonneg b) hb
  · exact KuramotoRound4CubicPair.mh_opp_square_nonneg |a| |b| (abs_nonneg a) ha (abs_nonneg b) hb

theorem numeratorEnvelope_one : NumeratorEnvelope (-1) 7 7 := by
  refine ⟨by norm_num,by norm_num,?_⟩
  intro j a b ha hb
  refine ⟨cubic_same_shifted_numerator j 1 a b (by norm_num) (by norm_num) ha hb,
    cubic_adjacent_shifted_numerator j 1 7 a b (by norm_num) (by norm_num) (by norm_num) ha hb ?_,
    cubic_opposite_shifted_numerator j 1 7 a b (by norm_num) (by norm_num) ha hb ?_⟩
  · exact KuramotoRound4CubicPair.m1_adj_square_nonneg |a| |b| (abs_nonneg a) ha (abs_nonneg b) hb
  · exact KuramotoRound4CubicPair.m1_opp_square_nonneg |a| |b| (abs_nonneg a) ha (abs_nonneg b) hb

theorem numeratorEnvelope_three_halves : NumeratorEnvelope (-(3/2)) 9 11 := by
  refine ⟨by norm_num,by norm_num,?_⟩
  intro j a b ha hb
  refine ⟨cubic_same_shifted_numerator j (3/2) a b (by norm_num) (by norm_num) ha hb,
    cubic_adjacent_shifted_numerator j (3/2) 9 a b (by norm_num) (by norm_num) (by norm_num) ha hb ?_,
    cubic_opposite_shifted_numerator j (3/2) 11 a b (by norm_num) (by norm_num) ha hb ?_⟩
  · exact KuramotoRound4CubicPair.m3h_adj_square_nonneg |a| |b| (abs_nonneg a) ha (abs_nonneg b) hb
  · exact KuramotoRound4CubicPair.m3h_opp_square_nonneg |a| |b| (abs_nonneg a) ha (abs_nonneg b) hb

def parameterShiftedPair (k : ℝ) (j l : Fin 4) (w z a b : ℝ) : ℝ :=
  w*z*numerator j l k a b+5*w*a^2+5*z*b^2

theorem parameterShiftedPair_symm (k : ℝ) (j l : Fin 4) (w z a b : ℝ) :
    parameterShiftedPair k j l w z a b=parameterShiftedPair k l j z w b a := by
  unfold parameterShiftedPair
  rw [numerator_symm]
  ring

theorem parameter_weighted_shift_identity (k : ℝ) (j l : Fin 4) (w z a b : ℝ)
    (hw : w*radical a=1) (hz : z*radical b=1) :
    w*z*(numerator j l k a b+5*a^2*radical b+5*b^2*radical a)=
      parameterShiftedPair k j l w z a b := by
  calc
    _ = w*z*numerator j l k a b+5*w*a^2*(z*radical b)+5*z*b^2*(w*radical a) := by ring
    _ = _ := by rw [hw,hz]; unfold parameterShiftedPair; ring

theorem parameter_weighted_quartic (q w z a b : ℝ)
    (hw : w*radical a=1) (hz : z*radical b=1) :
    w*z*(q*a^2*b^2*radical a*radical b)=q*a^2*b^2 := by
  calc
    _ = q*a^2*b^2*(w*z*radical a*radical b) := by ring
    _ = _ := by rw [weighted_radical_identity w z a b hw hz]; ring

theorem parameter_weighted_bounds {k ca co : ℝ} (hc : NumeratorEnvelope k ca co)
    (j : Fin 4) (w z a b : ℝ) (hw0 : 0≤w) (hz0 : 0≤z)
    (hw : w*radical a=1) (hz : z*radical b=1) (ha : |a|≤1) (hb : |b|≤1) :
    0≤parameterShiftedPair k j j w z a b ∧
    -ca*a^2*b^2≤parameterShiftedPair k j (j+1) w z a b ∧
    parameterShiftedPair k j (j+2) w z a b≤co*a^2*b^2 := by
  obtain ⟨hs,had,ho⟩ := hc.2.2 j a b ha hb
  have hs' := mul_nonneg (mul_nonneg hw0 hz0) hs
  have had' := mul_le_mul_of_nonneg_left had (mul_nonneg hw0 hz0)
  have ho' := mul_le_mul_of_nonneg_left ho (mul_nonneg hw0 hz0)
  rw [parameter_weighted_shift_identity k j j w z a b hw hz] at hs'
  rw [parameter_weighted_shift_identity k j (j+1) w z a b hw hz,
    parameter_weighted_quartic (-ca) w z a b hw hz] at had'
  rw [parameter_weighted_shift_identity k j (j+2) w z a b hw hz,
    parameter_weighted_quartic co w z a b hw hz] at ho'
  exact ⟨hs',had',ho'⟩

end KuramotoCore.Round12.Projective

end

#print axioms KuramotoCore.Round12.Projective.numeratorEnvelope_zero
#print axioms KuramotoCore.Round12.Projective.numeratorEnvelope_half
#print axioms KuramotoCore.Round12.Projective.numeratorEnvelope_one
#print axioms KuramotoCore.Round12.Projective.numeratorEnvelope_three_halves
#print axioms KuramotoCore.Round12.Projective.parameter_weighted_bounds
