import MixedRowSchur

namespace KuramotoCore.Round12.IdealStar

theorem capacity_square_losses (E A u : ℝ) (hE : 0≤E) (hu : 0≤u)
    (huA : u≤A) (hcap : A+u≤2*E) :
    u^2≤E^2 ∧ u^2≤A^2 ∧ 4*E*(A-E)≤A^2-u^2 := by
  have huE : u≤E := by linarith
  have h0 := mul_nonneg (show 0≤E-u by linarith) (show 0≤E+u by linarith)
  have h1 := mul_nonneg (show 0≤A-u by linarith) (show 0≤A+u by linarith)
  have h2 := mul_nonneg (show 0≤2*E-A-u by linarith) (show 0≤2*E-A+u by linarith)
  exact ⟨by nlinarith only [h0],by nlinarith only [h1],by nlinarith only [h2]⟩

/-- An explicit interval of response multipliers controls every ideal mixed
row. eta is an optional quantitative margin; no angle or radial denominator is
divided out, so zero coordinate cases are retained. -/
theorem mixed_row_weight_interval (μ E O A B u v a b η : ℝ)
    (hE : 0<E) (hO : 0<O) (hd : 0<μ-E-O)
    (ha : 0≤a) (hb : 0≤b) (hη : 0≤η)
    (hu : 0≤u) (hv : 0≤v) (huA : u≤A) (hvB : v≤B)
    (hcapA : A+u≤2*E) (hcapB : B+v≤2*O) (hdegree : μ≤A+B)
    (hfirst : (a+b+η)*E^2≤4*b*O*(μ-E-O))
    (hsecond : (a+b+η)*O^2≤4*a*E*(μ-E-O)) :
    a*u^2*(u^2+v^2-A^2)+b*v^2*(u^2+v^2-B^2)≤-η*u^2*v^2 := by
  obtain ⟨huE,huAsq,hAloss⟩ := capacity_square_losses E A u hE.le hu huA hcapA
  obtain ⟨hvO,hvBsq,hBloss⟩ := capacity_square_losses O B v hO.le hv hvB hcapB
  let K := a+b+η
  let d := μ-E-O
  have hK : 0≤K := by dsimp only [K];positivity
  have hd0 : 0≤d := hd.le
  have hA0 : 0≤A^2-u^2 := sub_nonneg.mpr huAsq
  have hB0 : 0≤B^2-v^2 := sub_nonneg.mpr hvBsq
  have hfirst' : K*E^2≤4*b*O*d := hfirst
  have hsecond' : K*O^2≤4*a*E*d := hsecond
  have hU : K*u^2≤4*b*O*d := (mul_le_mul_of_nonneg_left huE hK).trans hfirst'
  have hV : K*v^2≤4*a*E*d := (mul_le_mul_of_nonneg_left hvO hK).trans hsecond'
  by_cases hAE : A≤E
  · have hdB : d≤B-O := by dsimp only [d];linarith
    have hcoef : K*u^2≤b*(B^2-v^2) := by
      calc
        _ ≤ 4*b*O*d := hU
        _ ≤ 4*b*O*(B-O) := mul_le_mul_of_nonneg_left hdB (by positivity)
        _ ≤ b*(B^2-v^2) := by
          have hh := mul_le_mul_of_nonneg_left hBloss hb
          nlinarith only [hh]
    have hm := mul_le_mul_of_nonneg_right hcoef (sq_nonneg v)
    have hdrop := mul_nonneg (mul_nonneg ha (sq_nonneg u)) hA0
    dsimp only [K] at hm
    nlinarith only [hm,hdrop]
  by_cases hBO : B≤O
  · have hdA : d≤A-E := by dsimp only [d];linarith
    have hcoef : K*v^2≤a*(A^2-u^2) := by
      calc
        _ ≤ 4*a*E*d := hV
        _ ≤ 4*a*E*(A-E) := mul_le_mul_of_nonneg_left hdA (by positivity)
        _ ≤ a*(A^2-u^2) := by
          have hh := mul_le_mul_of_nonneg_left hAloss ha
          nlinarith only [hh]
    have hm := mul_le_mul_of_nonneg_right hcoef (sq_nonneg u)
    have hdrop := mul_nonneg (mul_nonneg hb (sq_nonneg v)) hB0
    dsimp only [K] at hm
    nlinarith only [hm,hdrop]
  have hAE0 : 0≤A-E := by linarith
  have hBO0 : 0≤B-O := by linarith
  have hleft : K*u^2*v^2*(A-E)≤d*a*u^2*(A^2-u^2) := by
    have hh := mul_le_mul_of_nonneg_right hV (mul_nonneg (sq_nonneg u) hAE0)
    have hl := mul_le_mul_of_nonneg_left hAloss (mul_nonneg (mul_nonneg hd0 ha) (sq_nonneg u))
    nlinarith only [hh,hl]
  have hright : K*u^2*v^2*(B-O)≤d*b*v^2*(B^2-v^2) := by
    have hh := mul_le_mul_of_nonneg_right hU (mul_nonneg (sq_nonneg v) hBO0)
    have hl := mul_le_mul_of_nonneg_left hBloss (mul_nonneg (mul_nonneg hd0 hb) (sq_nonneg v))
    nlinarith only [hh,hl]
  have hdegree' : d≤A-E+(B-O) := by dsimp only [d];linarith
  have hm := mul_le_mul_of_nonneg_left hdegree' (mul_nonneg (mul_nonneg hK (sq_nonneg u)) (sq_nonneg v))
  have hresult : d*(a*u^2*(u^2+v^2-A^2)+b*v^2*(u^2+v^2-B^2)+η*u^2*v^2)≤0 := by
    dsimp only [K] at hleft hright hm
    nlinarith only [hleft,hright,hm]
  by_contra hh
  have hpos : 0<a*u^2*(u^2+v^2-A^2)+b*v^2*(u^2+v^2-B^2)+η*u^2*v^2 := by linarith
  exact (not_lt_of_ge hresult) (mul_pos hd hpos)

end KuramotoCore.Round12.IdealStar

#print axioms KuramotoCore.Round12.IdealStar.mixed_row_weight_interval
