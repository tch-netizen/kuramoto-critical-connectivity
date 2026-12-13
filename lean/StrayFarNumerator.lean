import StrayMultiplierPerturbation

namespace KuramotoCore.Round12.IdealStar

/-- A two-regime estimate avoids division by the ideal radial field. The
small-radial branch is controlled directly by the degree/coupling term. -/
theorem far_numerator_from_bounds (z P F w j η δ : ℝ)
    (hz : 0≤z) (hj : 0<j) (hj1 : j≤1) (hη : 0<η) (hη1 : η≤1)
    (hδ : 0≤δ) (hsmall : δ≤η*j^3/10000000)
    (hsmallradial : P≤2*z-j/32)
    (hideal : F≤-η*w) (hidentity : z*P≤F+14*δ)
    (hproduct : z^2*j/2≤w+15*δ) :
    P≤-η*j^2/512 := by
  by_cases hrad : z≤j/128
  · have hjη : η*j≤1 := by
      have hh := mul_le_mul hη1 hj1 hj.le (by norm_num : (0 : ℝ)≤1)
      nlinarith only [hh]
    have hh := mul_le_mul_of_nonneg_right hjη hj.le
    nlinarith only [hsmallradial,hrad,hh,hj]
  have hzpos : 0<z := lt_of_lt_of_le (by positivity : (0 : ℝ)<j/128) (le_of_not_ge hrad)
  have hprod := mul_le_mul_of_nonneg_left hproduct hη.le
  have hηδ := mul_le_mul_of_nonneg_right hη1 hδ
  have hupper : z*P≤-η*z^2*j/2+29*δ := by
    nlinarith only [hideal,hidentity,hprod,hηδ]
  have hscale1 : 0≤η*j*z*(z-j/128) :=
    mul_nonneg (mul_nonneg (mul_nonneg hη.le hj.le) hz) (by linarith only [hrad])
  have hscale2 : 0≤η*j^2*(z-j/128) :=
    mul_nonneg (mul_nonneg hη.le (sq_nonneg j)) (by linarith only [hrad])
  have hposcube : 0≤η*j^3 := by positivity
  have hresult : z*(P+η*j^2/512)≤0 := by
    nlinarith only [hupper,hsmall,hscale1,hscale2,hposcube]
  by_contra hh
  have hp : 0<P+η*j^2/512 := by linarith
  exact (not_lt_of_ge hresult) (mul_pos hzpos hp)

end KuramotoCore.Round12.IdealStar

#print axioms KuramotoCore.Round12.IdealStar.far_numerator_from_bounds
