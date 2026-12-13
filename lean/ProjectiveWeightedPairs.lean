import ProjectivePairEnvelopes

noncomputable section

namespace KuramotoCore.Round12.Projective

def shiftedPair (j l : Fin 4) (w z a b : ℝ) : ℝ :=
  w*z*numerator j l 0 a b + 5*w*a^2 + 5*z*b^2

theorem weighted_shift_identity (j l : Fin 4) (w z a b : ℝ)
    (hw : w*radical a=1) (hz : z*radical b=1) :
    w*z*(numerator j l 0 a b+5*a^2*radical b+5*b^2*radical a) =
      shiftedPair j l w z a b := by
  calc
    _ = w*z*numerator j l 0 a b+5*w*a^2*(z*radical b)+5*z*b^2*(w*radical a) := by ring
    _ = _ := by rw [hw,hz]; unfold shiftedPair; ring

theorem weighted_radical_identity (w z a b : ℝ)
    (hw : w*radical a=1) (hz : z*radical b=1) :
    w*z*radical a*radical b=1 := by
  calc
    _ = (w*radical a)*(z*radical b) := by ring
    _ = _ := by rw [hw,hz]; norm_num

theorem same_shiftedPair_nonneg (j : Fin 4) (w z a b : ℝ)
    (hw0 : 0≤w) (hz0 : 0≤z) (hw : w*radical a=1) (hz : z*radical b=1)
    (ha : |a|≤1) (hb : |b|≤1) : 0≤shiftedPair j j w z a b := by
  have hh := mul_nonneg (mul_nonneg hw0 hz0) (same_shifted_numerator_nonneg j a b ha hb)
  rw [weighted_shift_identity j j w z a b hw hz] at hh
  exact hh

theorem adjacent_shiftedPair_lower (j : Fin 4) (w z a b : ℝ)
    (hw0 : 0≤w) (hz0 : 0≤z) (hw : w*radical a=1) (hz : z*radical b=1)
    (ha : |a|≤1) (hb : |b|≤1) : -3*a^2*b^2≤shiftedPair j (j+1) w z a b := by
  have hh := mul_le_mul_of_nonneg_left (adjacent_shifted_numerator_lower j a b ha hb)
    (mul_nonneg hw0 hz0)
  rw [weighted_shift_identity j (j+1) w z a b hw hz] at hh
  have he : w*z*(-3*a^2*b^2*radical a*radical b) = -3*a^2*b^2 := by
    calc
      _ = -3*a^2*b^2*(w*z*radical a*radical b) := by ring
      _ = _ := by rw [weighted_radical_identity w z a b hw hz]; ring
  rwa [he] at hh

theorem opposite_shiftedPair_upper (j : Fin 4) (w z a b : ℝ)
    (hw0 : 0≤w) (hz0 : 0≤z) (hw : w*radical a=1) (hz : z*radical b=1)
    (ha : |a|≤1) (hb : |b|≤1) : shiftedPair j (j+2) w z a b≤4*a^2*b^2 := by
  have hh := mul_le_mul_of_nonneg_left (opposite_shifted_numerator_upper j a b ha hb)
    (mul_nonneg hw0 hz0)
  rw [weighted_shift_identity j (j+2) w z a b hw hz] at hh
  have he : w*z*(4*a^2*b^2*radical a*radical b) = 4*a^2*b^2 := by
    calc
      _ = 4*a^2*b^2*(w*z*radical a*radical b) := by ring
      _ = _ := by rw [weighted_radical_identity w z a b hw hz]; ring
  rwa [he] at hh

theorem same_numerator_nonneg (j : Fin 4) (a b : ℝ) (ha : |a|≤1) (hb : |b|≤1) :
    0≤numerator j j 0 a b := by
  have hab : |a| * |b| ≤ 1 := by
    calc
      _ ≤ 1*1 := mul_le_mul ha hb (abs_nonneg b) (by norm_num)
      _ = _ := by norm_num
  have hn := neg_abs_le (a*b)
  rw [abs_mul] at hn
  rw [same_numerator]
  simpa using mul_nonneg (show 0≤3+a*b by linarith only [hab,hn]) (sq_nonneg (a-b))

theorem adjacent_numerator_nonpos (j : Fin 4) (a b : ℝ) (ha : |a|≤1) (hb : |b|≤1) :
    numerator j (j+1) 0 a b≤0 := by
  have had := le_abs_self a
  have hbd := neg_le_abs b
  have hp := mul_nonneg (sq_nonneg (a-b)) (show 0≤2-(a-b) by linarith only [ha,hb,had,hbd])
  rw [adjacent_numerator]
  nlinarith only [hp]

theorem opposite_numerator_le_radicals (j : Fin 4) (a b : ℝ) (ha : |a|≤1) (hb : |b|≤1) :
    numerator j (j+2) 0 a b≤-4*radical a*radical b := by
  have hab : |a| * |b| ≤ 1 := by
    calc
      _ ≤ 1*1 := mul_le_mul ha hb (abs_nonneg b) (by norm_num)
      _ = _ := by norm_num
  have hn := neg_abs_le (a*b)
  rw [abs_mul] at hn
  have hp := mul_nonneg (show 0≤1+a*b by linarith only [hab,hn]) (sq_nonneg (a+b))
  have hra : (radical a)^2=1+a^2 := Real.sq_sqrt (by positivity)
  have hrb : (radical b)^2=1+b^2 := Real.sq_sqrt (by positivity)
  have hh := sq_nonneg (radical a-radical b)
  rw [opposite_numerator]
  nlinarith only [hp,hra,hrb,hh]

theorem opposite_weighted_numerator_le (j : Fin 4) (w z a b : ℝ)
    (hw0 : 0≤w) (hz0 : 0≤z) (hw : w*radical a=1) (hz : z*radical b=1)
    (ha : |a|≤1) (hb : |b|≤1) : w*z*numerator j (j+2) 0 a b≤-4 := by
  have hh := mul_le_mul_of_nonneg_left (opposite_numerator_le_radicals j a b ha hb)
    (mul_nonneg hw0 hz0)
  have he : w*z*(-4*radical a*radical b) = -4 := by
    calc
      _ = -4*(w*z*radical a*radical b) := by ring
      _ = _ := by rw [weighted_radical_identity w z a b hw hz]; ring
  rwa [he] at hh

end KuramotoCore.Round12.Projective

end

#print axioms KuramotoCore.Round12.Projective.same_shiftedPair_nonneg
#print axioms KuramotoCore.Round12.Projective.adjacent_shiftedPair_lower
#print axioms KuramotoCore.Round12.Projective.opposite_shiftedPair_upper
#print axioms KuramotoCore.Round12.Projective.opposite_weighted_numerator_le
