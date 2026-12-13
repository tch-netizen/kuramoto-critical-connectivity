import ProjectiveCoordinates

namespace KuramotoCore.Round12.ProjectiveMoments

/-- Exact scalar envelopes used by the projective moment domain. -/
theorem radical_bounds {s : ℝ} (hs0 : 0≤s) (hs1 : s≤1) :
    1+(2/5)*s≤Real.sqrt (1+s) ∧ Real.sqrt (1+s)≤1+s/2 ∧
    1+s/2-s^2/8≤Real.sqrt (1+s) ∧
    Real.sqrt (1+s)≤1+s/2-(2/25)*s^2 ∧ Real.sqrt (1+s)≤10/7 := by
  have hroot := Real.sqrt_nonneg (1+s)
  have hsquare := Real.sq_sqrt (show 0≤1+s by positivity)
  have hs2 : s^2≤s := by nlinarith only [mul_nonneg hs0 (sub_nonneg.mpr hs1)]
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply (sq_le_sq₀ (by positivity : 0≤1+(2/5)*s) hroot).mp
    nlinarith only [hsquare,hs2,hs0]
  · apply (sq_le_sq₀ hroot (by positivity : 0≤1+s/2)).mp
    nlinarith only [hsquare,sq_nonneg s]
  · have hlow : 0≤1+s/2-s^2/8 := by nlinarith only [hs2,hs0]
    apply (sq_le_sq₀ hlow hroot).mp
    have hp := mul_nonneg (pow_nonneg hs0 3) (show 0≤8-s by linarith only [hs1])
    nlinarith only [hsquare,hp]
  · have hupp : 0≤1+s/2-(2/25)*s^2 := by nlinarith only [hs2,hs0]
    apply (sq_le_sq₀ hroot hupp).mp
    have hf : 0≤9/100-(2/25)*s+(4/625)*s^2 := by nlinarith only [hs1,sq_nonneg s]
    have hp := mul_nonneg (sq_nonneg s) hf
    nlinarith only [hsquare,hp]
  · nlinarith only [hsquare,hs1,hroot]

end KuramotoCore.Round12.ProjectiveMoments

#print axioms KuramotoCore.Round12.ProjectiveMoments.radical_bounds
