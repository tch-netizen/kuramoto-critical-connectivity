import ProjectiveRadicals

namespace KuramotoCore.Round12.ProjectiveMoments

/-- Every inequality is for a physical projective atom, including its cosine weight. -/
theorem scalar_domain {w a : ℝ} (hw : 0≤w) (ha : |a|≤1)
    (hphys : w*Real.sqrt (1+a^2)=1) :
    0≤w ∧ 0≤w-w*a^2 ∧ 0≤w*a^2+w*a^3 ∧ 0≤w*a^2-w*a^3 ∧
    0≤w*a^4 ∧ 0≤w*a^2-w*a^4 ∧
    0≤1-w-(2/5)*(w*a^2) ∧ 0≤(w*a^2)/2-(1-w) ∧
    0≤1-w-(w*a^2)/2+(w*a^4)/8 ∧
    0≤(w*a^2)/2-(2/25)*(w*a^4)-(1-w) ∧
    0≤a^2-w*a^2-(2/5)*(w*a^4) ∧
    0≤w*a^2+(w*a^4)/2-a^2 ∧ 0≤(10/7)*(w*a^2)-a^2 := by
  have hs0 := sq_nonneg a
  have hs1 := (sq_le_one_iff_abs_le_one a).mpr ha
  obtain ⟨hl1,hu1,hl2,hu2,hu3⟩ := radical_bounds hs0 hs1
  have hl1w := mul_le_mul_of_nonneg_left hl1 hw
  have hu1w := mul_le_mul_of_nonneg_left hu1 hw
  have hl2w := mul_le_mul_of_nonneg_left hl2 hw
  have hu2w := mul_le_mul_of_nonneg_left hu2 hw
  have hu3w := mul_le_mul_of_nonneg_left hu3 hw
  rw [hphys] at hl1w hu1w hl2w hu2w hu3w
  have hamin : -1≤a := (abs_le.mp ha).1
  have hamax : a≤1 := (abs_le.mp ha).2
  have hb := mul_nonneg hw (sub_nonneg.mpr hs1)
  have hbp := mul_nonneg (mul_nonneg hw hs0) (show 0≤1+a by linarith only [hamin])
  have hbm := mul_nonneg (mul_nonneg hw hs0) (sub_nonneg.mpr hamax)
  have hd := mul_nonneg hw (pow_nonneg hs0 2)
  have hbd := mul_nonneg (mul_nonneg hw hs0) (sub_nonneg.mpr hs1)
  have hz1 := mul_le_mul_of_nonneg_right hl1w hs0
  have hz2 := mul_le_mul_of_nonneg_right hu1w hs0
  have hz3 := mul_le_mul_of_nonneg_right hu3w hs0
  refine ⟨hw,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · nlinarith only [hb]
  · nlinarith only [hbp]
  · nlinarith only [hbm]
  · nlinarith only [hd]
  · nlinarith only [hbd]
  · nlinarith only [hl1w]
  · nlinarith only [hu1w]
  · nlinarith only [hl2w]
  · nlinarith only [hu2w]
  · nlinarith only [hz1]
  · nlinarith only [hz2]
  · nlinarith only [hz3]

end KuramotoCore.Round12.ProjectiveMoments

#print axioms KuramotoCore.Round12.ProjectiveMoments.scalar_domain
