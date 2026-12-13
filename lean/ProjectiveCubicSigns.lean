import ProjectiveWeightedPairs

namespace KuramotoCore.Round12.Projective

def cubicAdjacentCost (s u v : ℝ) : ℝ :=
  2*(u+v)^2+(u+v)^3+s*(u^3+v^3)*(1-u*v)

def cubicOppositeMinimum (s u v : ℝ) : ℝ :=
  4+3*(u^2+v^2)+2*u^2*v^2-s*(u^4+v^4)-u*v*(2+(1+s)*(u^2+v^2))

theorem cubicAdjacentCost_symm (s u v : ℝ) : cubicAdjacentCost s u v=cubicAdjacentCost s v u := by
  unfold cubicAdjacentCost
  ring

theorem cubic_cost_sign_difference (s u v : ℝ) :
    cubicAdjacentCost s u v-(2*(u-v)^2+(u-v)^3+s*(u^3-v^3)*(1+u*v)) =
      2*v*(4*u+(3-s)*u^2+s*u^2*(1-u^2)+(1+s)*v^2) := by
  unfold cubicAdjacentCost
  ring

theorem cubic_cost_nonnegative_signs (s u v : ℝ) (hs0 : 0≤s) (hs1 : s≤3/2)
    (hu0 : 0≤u) (hu1 : u≤1) (hv0 : 0≤v) (hv1 : v≤1) :
    2*(u-v)^2-(u-v)^3-s*(u^3-v^3)*(1+u*v)≤cubicAdjacentCost s u v := by
  have huv : u*v≤1 := by nlinarith only [mul_le_mul hu1 hv1 hv0 (by norm_num : (0 : ℝ)≤1)]
  have hu2 : u^2≤1 := (sq_le_one_iff_abs_le_one u).2 (by simpa only [abs_of_nonneg hu0] using hu1)
  by_cases hvu : v≤u
  · have hd : 0≤u-v := sub_nonneg.mpr hvu
    have hc : 0≤u^3-v^3 := by
      have hpoly : u^3-v^3=(u-v)*(u^2+u*v+v^2) := by ring
      rw [hpoly]
      positivity
    have h1 := pow_nonneg hd 3
    have h2 := mul_nonneg (mul_nonneg hs0 hc) (show 0≤1+u*v by positivity)
    have h3 : 0≤(u+v)^3 := by positivity
    have h4 := mul_nonneg (mul_nonneg hs0 (show 0≤u^3+v^3 by positivity)) (sub_nonneg.mpr huv)
    have h5 := mul_nonneg hu0 hv0
    unfold cubicAdjacentCost
    nlinarith only [h1,h2,h3,h4,h5]
  · have hdiff := cubic_cost_sign_difference s v u
    have hp : 0≤2*u*(4*v+(3-s)*v^2+s*v^2*(1-v^2)+(1+s)*u^2) := by
      have hv2 : v^2≤1 := (sq_le_one_iff_abs_le_one v).2 (by simpa only [abs_of_nonneg hv0] using hv1)
      have hs3 : 0≤3-s := by linarith only [hs1]
      have hvv : 0≤1-v^2 := sub_nonneg.mpr hv2
      positivity
    rw [cubicAdjacentCost_symm s v u] at hdiff
    nlinarith only [hdiff,hp]

/-- The worst signed adjacent cost occurs for opposite signs. No restriction
to equal offsets or a one-dimensional slice is made. -/
theorem cubic_signed_adjacent_cost (s a b : ℝ) (hs0 : 0≤s) (hs1 : s≤3/2)
    (ha : |a|≤1) (hb : |b|≤1) :
    2*(a-b)^2-(a-b)^3-s*(a^3-b^3)*(1+a*b)≤cubicAdjacentCost s |a| |b| := by
  by_cases ha0 : 0≤a <;> by_cases hb0 : 0≤b
  · rw [abs_of_nonneg ha0,abs_of_nonneg hb0]
    exact cubic_cost_nonnegative_signs s a b hs0 hs1 ha0 ((le_abs_self a).trans ha)
      hb0 ((le_abs_self b).trans hb)
  · have hbn : b<0 := lt_of_not_ge hb0
    have hb' : 0≤-b := by linarith only [hbn]
    have ha1 : a≤1 := (le_abs_self a).trans ha
    have hb1 : -b≤1 := (neg_le_abs b).trans hb
    have huv : a*(-b)≤1 := by nlinarith only [mul_le_mul ha1 hb1 hb' (by norm_num : (0 : ℝ)≤1)]
    have h1 : 0≤(a-b)^3 := pow_nonneg (by linarith only [ha0,hbn]) 3
    have h2 : 0≤s*(a^3+(-b)^3)*(1-a*(-b)) := by
      have hfac := sub_nonneg.mpr huv
      positivity
    rw [abs_of_nonneg ha0,abs_of_neg hbn]
    unfold cubicAdjacentCost
    nlinarith only [h1,h2]
  · have han : a<0 := lt_of_not_ge ha0
    rw [abs_of_neg han,abs_of_nonneg hb0]
    unfold cubicAdjacentCost
    ring_nf
    exact le_rfl
  · have han : a<0 := lt_of_not_ge ha0
    have hbn : b<0 := lt_of_not_ge hb0
    have hh := cubic_cost_nonnegative_signs s (-b) (-a) hs0 hs1
      (by linarith only [hbn]) ((neg_le_abs b).trans hb)
      (by linarith only [han]) ((neg_le_abs a).trans ha)
    rw [abs_of_neg han,abs_of_neg hbn]
    rw [cubicAdjacentCost_symm s (-a) (-b)]
    convert hh using 1
    ring

theorem cubic_opposite_sign_difference (s a b : ℝ) :
    ((1+a*b)*(4+(a+b)^2)+2*(a-b)^2-s*(a^3-b^3)*(a-b))-
      cubicOppositeMinimum s |a| |b| =
      (a*b+|a| * |b|)*(2+(1+s)*(a^2+b^2)) := by
  unfold cubicOppositeMinimum
  have ha4 : |a|^4=a^4 := by nlinarith only [sq_abs a]
  have hb4 : |b|^4=b^4 := by nlinarith only [sq_abs b]
  rw [sq_abs,sq_abs,ha4,hb4]
  ring

theorem cubic_signed_opposite_cost (s a b : ℝ) (hs0 : 0≤s) :
    cubicOppositeMinimum s |a| |b|≤
      (1+a*b)*(4+(a+b)^2)+2*(a-b)^2-s*(a^3-b^3)*(a-b) := by
  have hab : 0≤a*b+|a| * |b| := by
    have hh := neg_abs_le (a*b)
    rw [abs_mul] at hh
    linarith only [hh]
  have hp := mul_nonneg hab (show 0≤2+(1+s)*(a^2+b^2) by positivity)
  have he := cubic_opposite_sign_difference s a b
  linarith only [hp,he]

end KuramotoCore.Round12.Projective

#print axioms KuramotoCore.Round12.Projective.cubic_signed_adjacent_cost
#print axioms KuramotoCore.Round12.Projective.cubic_signed_opposite_cost
