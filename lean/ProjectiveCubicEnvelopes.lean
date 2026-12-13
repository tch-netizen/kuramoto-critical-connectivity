import ProjectiveCubicPairPolynomial
import ProjectiveCubicSigns

noncomputable section

namespace KuramotoCore.Round12.Projective

private theorem lo_squared_nonneg (u : ℝ) (hu : 0≤u) (hu1 : u≤1) :
    0≤KuramotoRound4Pair.lo (u^2) := by
  have h2 : u^2≤1 := (sq_le_one_iff_abs_le_one u).2 (by simpa only [abs_of_nonneg hu] using hu1)
  have h4 := mul_nonneg (sq_nonneg u) (sub_nonneg.mpr h2)
  unfold KuramotoRound4Pair.lo
  nlinarith only [h4,sq_nonneg u]

theorem cubic_adjacent_radical_numerator (s ca u v : ℝ) (hca : 0≤ca)
    (hu : 0≤u) (hu1 : u≤1) (hv : 0≤v) (hv1 : v≤1)
    (hp : 0≤KuramotoRound4CubicPair.padj s ca u v) :
    0≤ca*u^2*v^2*radical u*radical v+5*u^2*radical v+5*v^2*radical u-cubicAdjacentCost s u v := by
  have hu2 := (sq_le_one_iff_abs_le_one u).2 (by simpa only [abs_of_nonneg hu] using hu1)
  have hv2 := (sq_le_one_iff_abs_le_one v).2 (by simpa only [abs_of_nonneg hv] using hv1)
  have hru := KuramotoRound4Pair.radical_enclosure (u^2) (sq_nonneg u) hu2
  have hrv := KuramotoRound4Pair.radical_enclosure (v^2) (sq_nonneg v) hv2
  change KuramotoRound4Pair.lo (u^2)≤radical u ∧ _ at hru
  change KuramotoRound4Pair.lo (v^2)≤radical v ∧ _ at hrv
  have hprod := mul_le_mul hru.1 hrv.1 (lo_squared_nonneg v hv hv1) (radical_pos u).le
  have hm := mul_le_mul_of_nonneg_left hprod (show 0≤ca*u^2*v^2 by positivity)
  have hm1 := mul_le_mul_of_nonneg_left hrv.1 (show 0≤5*u^2 by positivity)
  have hm2 := mul_le_mul_of_nonneg_left hru.1 (show 0≤5*v^2 by positivity)
  unfold KuramotoRound4CubicPair.padj at hp
  unfold cubicAdjacentCost
  nlinarith only [hp,hm,hm1,hm2]

theorem cubic_opposite_radical_numerator (s co u v : ℝ) (hco : 0≤co)
    (hu : 0≤u) (hu1 : u≤1) (hv : 0≤v) (hv1 : v≤1)
    (hp : 0≤KuramotoRound4CubicPair.popp s co u v) :
    0≤co*u^2*v^2*radical u*radical v+cubicOppositeMinimum s u v-
      5*u^2*radical v-5*v^2*radical u := by
  have hu2 := (sq_le_one_iff_abs_le_one u).2 (by simpa only [abs_of_nonneg hu] using hu1)
  have hv2 := (sq_le_one_iff_abs_le_one v).2 (by simpa only [abs_of_nonneg hv] using hv1)
  have hru := KuramotoRound4CubicPair.cubic_radical_enclosure (u^2) (sq_nonneg u) hu2
  have hrv := KuramotoRound4CubicPair.cubic_radical_enclosure (v^2) (sq_nonneg v) hv2
  change KuramotoRound4Pair.lo (u^2)≤radical u ∧ radical u≤_ at hru
  change KuramotoRound4Pair.lo (v^2)≤radical v ∧ radical v≤_ at hrv
  have hprod := mul_le_mul hru.1 hrv.1 (lo_squared_nonneg v hv hv1) (radical_pos u).le
  have hm := mul_le_mul_of_nonneg_left hprod (show 0≤co*u^2*v^2 by positivity)
  have hm1 := mul_le_mul_of_nonneg_left hrv.2 (show 0≤5*u^2 by positivity)
  have hm2 := mul_le_mul_of_nonneg_left hru.2 (show 0≤5*v^2 by positivity)
  unfold KuramotoRound4CubicPair.popp at hp
  unfold cubicOppositeMinimum
  nlinarith only [hp,hm,hm1,hm2]

theorem cubic_same_shifted_numerator (j : Fin 4) (s a b : ℝ)
    (_hs0 : 0≤s) (hs1 : s≤3/2) (ha : |a|≤1) (hb : |b|≤1) :
    0≤numerator j j (-s) a b+5*a^2*radical b+5*b^2*radical a := by
  have ha2 := (sq_le_one_iff_abs_le_one a).2 ha
  have hb2 := (sq_le_one_iff_abs_le_one b).2 hb
  have hab : a*b≤1 := by
    calc
      a*b≤|a*b| := le_abs_self _
      _ = |a| * |b| := abs_mul _ _
      _ ≤ 1*1 := mul_le_mul ha hb (abs_nonneg b) (by norm_num)
      _ = _ := by norm_num
  have hC : 0≤a^2+a*b+b^2 := by nlinarith only [sq_nonneg (a+b),sq_nonneg a,sq_nonneg b]
  have hcoef := KuramotoRound4CubicPair.same_coefficient_identity s a b
  have hp1 := mul_nonneg (show 0≤(3/2 : ℝ) by norm_num) (sub_nonneg.mpr ha2)
  have hp2 := mul_nonneg (show 0≤(3/2 : ℝ) by norm_num) (sub_nonneg.mpr hb2)
  have hp3 := mul_nonneg (show 0≤(1/2 : ℝ) by norm_num) (sub_nonneg.mpr hab)
  have hp4 := mul_nonneg (sub_nonneg.mpr hs1) hC
  have hq : 0≤3+a*b-s*(a^2+a*b+b^2)+1/2 := by linarith only [hcoef,hp1,hp2,hp3,hp4]
  have hp := mul_nonneg hq (sq_nonneg (a-b))
  have hra : 1≤radical a := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ)≤1+a^2 by nlinarith only [sq_nonneg a])
  have hrb : 1≤radical b := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ)≤1+b^2 by nlinarith only [sq_nonneg b])
  have hpa := mul_le_mul_of_nonneg_left hra (show 0≤5*b^2 by positivity)
  have hpb := mul_le_mul_of_nonneg_left hrb (show 0≤5*a^2 by positivity)
  rw [same_numerator]
  nlinarith only [hp,hpa,hpb,sq_nonneg (a+b),sq_nonneg a,sq_nonneg b]

theorem cubic_adjacent_shifted_numerator (j : Fin 4) (s ca a b : ℝ)
    (hs0 : 0≤s) (hs1 : s≤3/2) (hca : 0≤ca) (ha : |a|≤1) (hb : |b|≤1)
    (hp : 0≤KuramotoRound4CubicPair.padj s ca |a| |b|) :
    -ca*a^2*b^2*radical a*radical b≤
      numerator j (j+1) (-s) a b+5*a^2*radical b+5*b^2*radical a := by
  have hh := cubic_adjacent_radical_numerator s ca |a| |b| hca (abs_nonneg a) ha (abs_nonneg b) hb hp
  simp only [sq_abs,radical_abs] at hh
  have hc := cubic_signed_adjacent_cost s a b hs0 hs1 ha hb
  rw [adjacent_numerator]
  nlinarith only [hh,hc]

theorem cubic_opposite_shifted_numerator (j : Fin 4) (s co a b : ℝ)
    (hs0 : 0≤s) (hco : 0≤co) (ha : |a|≤1) (hb : |b|≤1)
    (hp : 0≤KuramotoRound4CubicPair.popp s co |a| |b|) :
    numerator j (j+2) (-s) a b+5*a^2*radical b+5*b^2*radical a≤
      co*a^2*b^2*radical a*radical b := by
  have hh := cubic_opposite_radical_numerator s co |a| |b| hco (abs_nonneg a) ha (abs_nonneg b) hb hp
  simp only [sq_abs,radical_abs] at hh
  have hc := cubic_signed_opposite_cost s a b hs0
  rw [opposite_numerator]
  nlinarith only [hh,hc]

end KuramotoCore.Round12.Projective

end

#print axioms KuramotoCore.Round12.Projective.cubic_same_shifted_numerator
#print axioms KuramotoCore.Round12.Projective.cubic_adjacent_shifted_numerator
#print axioms KuramotoCore.Round12.Projective.cubic_opposite_shifted_numerator
