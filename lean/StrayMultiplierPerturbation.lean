import StrayMultiplierInterval

namespace KuramotoCore.Round12.IdealStar

/-- A common additive enlargement of both capacities and loss of row degree
has an explicit bounded effect on each endpoint multiplier slack. -/
theorem endpoint_slack_shift (μ E O a b κ δ : ℝ)
    (hE : 0≤E ∧ E≤1) (hO : 0≤O ∧ O≤1)
    (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1)
    (hd : 0≤μ-E-O) (hδ : 0≤δ ∧ δ≤1)
    (hslack : κ≤4*b*O*(μ-E-O)-(a+b)*E^2) :
    κ-30*δ≤4*b*(O+δ)*(μ-δ-(E+δ)-(O+δ))-(a+b)*(E+δ)^2 := by
  have hK2 : a+b≤2 := by linarith [ha.2,hb.2]
  have hbo : b*O≤1 := by nlinarith [mul_le_mul hb.2 hO.2 hO.1 (by norm_num : (0 : ℝ)≤1)]
  have hboδ := mul_le_mul_of_nonneg_right hbo hδ.1
  have hδsq : δ^2≤δ := by nlinarith [hδ.1,hδ.2]
  have hbδsq : b*δ^2≤δ := by
    have hh := mul_le_mul_of_nonneg_right hb.2 (sq_nonneg δ)
    nlinarith only [hh,hδsq]
  have hKE : (a+b)*E≤2 := by
    have hh := mul_le_mul hK2 hE.2 hE.1 (by norm_num : (0 : ℝ)≤2)
    nlinarith only [hh]
  have hKEδ := mul_le_mul_of_nonneg_right hKE hδ.1
  have hKδsq : (a+b)*δ^2≤2*δ := by
    have hh := mul_le_mul_of_nonneg_right hK2 (sq_nonneg δ)
    nlinarith only [hh,hδsq]
  have hgain : 0≤4*b*δ*(μ-E-O) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hb.1) hδ.1) hd
  nlinarith only [hslack,hboδ,hbδsq,hKEδ,hKδsq,hgain]

theorem compatible_weights_under_additive_loss (μ E O a b κ δ : ℝ)
    (hE : 0≤E ∧ E≤1) (hO : 0≤O ∧ O≤1)
    (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1)
    (hd : 0≤μ-E-O) (hκ : 0≤κ) (hδ : 0≤δ ∧ δ≤1) (hloss : δ≤κ/60)
    (hfirst : κ≤4*b*O*(μ-E-O)-(a+b)*E^2)
    (hsecond : κ≤4*a*E*(μ-E-O)-(a+b)*O^2) :
    (a+b+κ/8)*(E+δ)^2≤4*b*(O+δ)*(μ-δ-(E+δ)-(O+δ)) ∧
    (a+b+κ/8)*(O+δ)^2≤4*a*(E+δ)*(μ-δ-(E+δ)-(O+δ)) := by
  have h0 := endpoint_slack_shift μ E O a b κ δ hE hO ha hb hd hδ hfirst
  have hd' : 0≤μ-O-E := by linarith
  have hsecond' : κ≤4*a*E*(μ-O-E)-(b+a)*O^2 := by nlinarith only [hsecond]
  have h1 := endpoint_slack_shift μ O E b a κ δ hO hE hb ha hd' hδ hsecond'
  have hEsq : (E+δ)^2≤4 := by nlinarith [hE.1,hE.2,hδ.1,hδ.2]
  have hOsq : (O+δ)^2≤4 := by nlinarith [hO.1,hO.2,hδ.1,hδ.2]
  have hEκ := mul_le_mul_of_nonneg_left hEsq (show 0≤κ/8 by positivity)
  have hOκ := mul_le_mul_of_nonneg_left hOsq (show 0≤κ/8 by positivity)
  constructor
  · nlinarith only [h0,hloss,hEκ]
  · nlinarith only [h1,hloss,hOκ]

end KuramotoCore.Round12.IdealStar

#print axioms KuramotoCore.Round12.IdealStar.compatible_weights_under_additive_loss
