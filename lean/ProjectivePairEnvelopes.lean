import ProjectivePairPolynomial
import ProjectiveTrial

noncomputable section

namespace KuramotoCore.Round12.Projective

def radical (a : ℝ) : ℝ := Real.sqrt (1+a^2)

theorem radical_pos (a : ℝ) : 0 < radical a := by
  unfold radical
  exact Real.sqrt_pos.2 (by nlinarith only [sq_nonneg a])

theorem radical_abs (a : ℝ) : radical |a| = radical a := by simp [radical]

private theorem lo_sq_nonneg (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ KuramotoRound4Pair.lo (u^2) := by
  have h2 : u^2 ≤ 1 := (sq_le_one_iff_abs_le_one u).2 (by simpa [abs_of_nonneg hu])
  have h4 : (u^2)^2 ≤ u^2 := by nlinarith only [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr h2)]
  unfold KuramotoRound4Pair.lo
  nlinarith only [sq_nonneg u, h4]

private theorem radical_enclosures (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    KuramotoRound4Pair.lo (u^2) ≤ radical u ∧ radical u ≤ KuramotoRound4Pair.hi (u^2) :=
  KuramotoRound4Pair.radical_enclosure (u^2) (sq_nonneg u)
    ((sq_le_one_iff_abs_le_one u).2 (by simpa [abs_of_nonneg hu]))

theorem adjacent_radical_numerator (u v : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ 3*u^2*v^2*radical u*radical v + 5*u^2*radical v + 5*v^2*radical u -
      (2+u+v)*(u+v)^2 := by
  have hp := KuramotoRound4Pair.adjacent_square_nonneg u v hu hu1 hv hv1
  have hlu := lo_sq_nonneg u hu hu1
  have hlv := lo_sq_nonneg v hv hv1
  have hru := radical_enclosures u hu hu1
  have hrv := radical_enclosures v hv hv1
  have hprod := mul_le_mul hru.1 hrv.1 hlv (radical_pos u).le
  have hm := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 3*u^2*v^2 by positivity)
  have hm1 := mul_le_mul_of_nonneg_left hrv.1 (show 0 ≤ 5*u^2 by positivity)
  have hm2 := mul_le_mul_of_nonneg_left hru.1 (show 0 ≤ 5*v^2 by positivity)
  unfold KuramotoRound4Pair.padj at hp
  nlinarith only [hp,hm,hm1,hm2]

theorem opposite_radical_numerator (u v : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ 4*u^2*v^2*radical u*radical v +
      (4+2*(u^2+v^2)+(1-u*v)*(u-v)^2) - 5*u^2*radical v - 5*v^2*radical u := by
  have hp := KuramotoRound4Pair.opposite_square_nonneg u v hu hu1 hv hv1
  have hlu := lo_sq_nonneg u hu hu1
  have hlv := lo_sq_nonneg v hv hv1
  have hru := radical_enclosures u hu hu1
  have hrv := radical_enclosures v hv hv1
  have hprod := mul_le_mul hru.1 hrv.1 hlv (radical_pos u).le
  have hm := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 4*u^2*v^2 by positivity)
  have hm1 := mul_le_mul_of_nonneg_left hrv.2 (show 0 ≤ 5*u^2 by positivity)
  have hm2 := mul_le_mul_of_nonneg_left hru.2 (show 0 ≤ 5*v^2 by positivity)
  unfold KuramotoRound4Pair.popp at hp
  nlinarith only [hp,hm,hm1,hm2]

theorem adjacent_signed_cost (a b : ℝ) :
    2*(a-b)^2-(a-b)^3 ≤ (2+|a|+|b|)*(|a|+|b|)^2 := by
  have hd : |a-b| ≤ |a|+|b| := abs_sub a b
  have hs : (a-b)^2 ≤ (|a|+|b|)^2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg (a-b)) (add_nonneg (abs_nonneg a) (abs_nonneg b))).2 hd
  have hn : -(a-b) ≤ |a|+|b| := (neg_le_abs _).trans hd
  calc
    _ = (2-(a-b))*(a-b)^2 := by ring
    _ ≤ (2+|a|+|b|)*(a-b)^2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hn]) (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

theorem opposite_signed_cost (a b : ℝ) :
    4+2*(|a|^2+|b|^2)+(1-|a| * |b|)*(|a|-|b|)^2 ≤
      (1+a*b)*(4+(a+b)^2)+2*(a-b)^2 := by
  have hab : 0 ≤ a*b+|a| * |b| := by
    have hh := neg_abs_le (a*b)
    rw [abs_mul] at hh
    linarith only [hh]
  have hp := mul_nonneg hab (show 0 ≤ 2+a^2+b^2 by positivity)
  have he : (1+a*b)*(4+(a+b)^2)+2*(a-b)^2 -
      (4+2*(|a|^2+|b|^2)+(1-|a| * |b|)*(|a|-|b|)^2) =
      (a*b+|a| * |b|)*(2+a^2+b^2) := by
    simp only [sub_sq, sq_abs]
    ring_nf
    simp only [sq_abs]
    ring
  linarith only [hp,he]

theorem same_shifted_numerator_nonneg (j : Fin 4) (a b : ℝ)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    0 ≤ numerator j j 0 a b + 5*a^2*radical b + 5*b^2*radical a := by
  have hab : |a| * |b| ≤ 1 := by
    calc
      _ ≤ 1*1 := mul_le_mul ha hb (abs_nonneg b) (by norm_num)
      _ = _ := by norm_num
  have hn := neg_abs_le (a*b)
  rw [abs_mul] at hn
  rw [same_numerator]
  have hp : 0 ≤ (3+a*b)*(a-b)^2 :=
    mul_nonneg (by linarith only [hab,hn]) (sq_nonneg _)
  have hpa : 0 ≤ 5*a^2*radical b := mul_nonneg (by positivity) (radical_pos b).le
  have hpb : 0 ≤ 5*b^2*radical a := mul_nonneg (by positivity) (radical_pos a).le
  nlinarith only [hp,hpa,hpb]

theorem adjacent_shifted_numerator_lower (j : Fin 4) (a b : ℝ)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    -3*a^2*b^2*radical a*radical b ≤
      numerator j (j+1) 0 a b + 5*a^2*radical b + 5*b^2*radical a := by
  have hp := adjacent_radical_numerator |a| |b| (abs_nonneg a) ha (abs_nonneg b) hb
  simp only [sq_abs,radical_abs] at hp
  have hc := adjacent_signed_cost a b
  rw [adjacent_numerator]
  nlinarith only [hp,hc]

theorem opposite_shifted_numerator_upper (j : Fin 4) (a b : ℝ)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    numerator j (j+2) 0 a b + 5*a^2*radical b + 5*b^2*radical a ≤
      4*a^2*b^2*radical a*radical b := by
  have hp := opposite_radical_numerator |a| |b| (abs_nonneg a) ha (abs_nonneg b) hb
  simp only [sq_abs,radical_abs] at hp
  have hc := opposite_signed_cost a b
  simp only [sq_abs] at hc
  rw [opposite_numerator]
  nlinarith only [hp,hc]

end KuramotoCore.Round12.Projective

end

#print axioms KuramotoCore.Round12.Projective.same_shifted_numerator_nonneg
#print axioms KuramotoCore.Round12.Projective.adjacent_shifted_numerator_lower
#print axioms KuramotoCore.Round12.Projective.opposite_shifted_numerator_upper
