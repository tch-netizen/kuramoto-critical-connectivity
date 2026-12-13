import StraySchurControl

namespace KuramotoCore.IdealStar

def mixedNumerator (E O u v A B : ℝ) : ℝ :=
  O^3*u^2*(u^2+v^2-A^2)+E^3*v^2*(u^2+v^2-B^2)

theorem mixed_remainder (E O u v A B : ℝ) :
    u^2*v^2*(E^3+O^3-4*E*O*(A+B-E-O))-mixedNumerator E O u v A B =
      O*u^2*(v^2*((2*E-A)^2-u^2)+(O^2-v^2)*(A^2-u^2))+
      E*v^2*(u^2*((2*O-B)^2-v^2)+(E^2-u^2)*(B^2-v^2)) := by
  unfold mixedNumerator
  ring

theorem mixed_numerator_upper {E O u v A B : ℝ}
    (hE : 0≤E) (hO : 0≤O) (hu : 0≤u) (hv : 0≤v)
    (huA : u≤A) (hvB : v≤B) (hAu : A+u≤2*E) (hBv : B+v≤2*O) :
    mixedNumerator E O u v A B≤u^2*v^2*(E^3+O^3-4*E*O*(A+B-E-O)) := by
  have hEu : u≤E := by linarith
  have hOv : v≤O := by linarith
  have h1 : 0≤(2*E-A)^2-u^2 := by nlinarith
  have h2 : 0≤(2*O-B)^2-v^2 := by nlinarith
  have h3 : 0≤A^2-u^2 := by nlinarith
  have h4 : 0≤B^2-v^2 := by nlinarith
  have h5 : 0≤E^2-u^2 := by nlinarith
  have h6 : 0≤O^2-v^2 := by nlinarith
  have hr := mixed_remainder E O u v A B
  have ha := mul_nonneg (mul_nonneg hO (sq_nonneg u))
    (add_nonneg (mul_nonneg (sq_nonneg v) h1) (mul_nonneg h6 h3))
  have hb := mul_nonneg (mul_nonneg hE (sq_nonneg v))
    (add_nonneg (mul_nonneg (sq_nonneg u) h2) (mul_nonneg h5 h4))
  linarith

theorem mixed_numerator_negative {E O u v A B μ : ℝ}
    (hE : 0<E) (hO : 0<O) (hu : 0<u) (hv : 0<v)
    (huA : u≤A) (hvB : v≤B) (hAu : A+u≤2*E) (hBv : B+v≤2*O)
    (hd : μ≤A+B) (hmargin : E^3+O^3<4*E*O*(μ-E-O)) :
    mixedNumerator E O u v A B<0 := by
  have hupper := mixed_numerator_upper hE.le hO.le hu.le hv.le huA hvB hAu hBv
  have hdegree := mul_le_mul_of_nonneg_left hd (by positivity : 0≤4*E*O)
  have hc : E^3+O^3-4*E*O*(A+B-E-O)<0 := by nlinarith only [hmargin,hdegree]
  exact lt_of_le_of_lt hupper (mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos hu) (sq_pos_of_pos hv)) hc)

theorem parent_maxima_margin {E O μ : ℝ}
    (hμ : 6929/10000≤μ) (hE : 0<E) (hO : 0<O)
    (hEu : E≤1-μ) (hOu : O≤1-μ)
    (hSl : 1/2≤E+O) (hSu : E+O≤1-2*μ/3) :
    E^3+O^3<4*E*O*(μ-E-O) := by
  let m : ℝ := 6929/10000
  let δ : ℝ := 1-m
  let s : ℝ := 1-2*m/3
  let S : ℝ := E+O
  have hmu : m≤μ := hμ
  have hδE : E≤δ := by dsimp [δ,m]; linarith
  have hδO : O≤δ := by dsimp [δ,m]; linarith
  have hSlo : 1/2≤S := hSl
  have hShi : S≤s := by dsimp [S,s,m]; linarith
  have hslo : (1/2:ℝ)≤s := by norm_num [s,m]
  have hproduct : δ*(S-δ)≤E*O := by
    have hp := mul_nonneg (sub_nonneg.mpr hδE) (sub_nonneg.mpr hδO)
    dsimp [S]
    nlinarith only [hp]
  have hfactor : 0≤4*m-S := by dsimp [s,m] at hShi ⊢; linarith
  have hproduct' := mul_le_mul_of_nonneg_right hproduct hfactor
  have hbracket : δ*(4*m+δ)-δ*(S+s)-(S^2+S*s+s^2)≤0 := by
    have hSS : (1/4:ℝ)≤S^2 := by nlinarith
    dsimp [s,δ,m] at *
    nlinarith
  have hdiff := mul_nonneg (show 0≤s-S by linarith) (neg_nonneg.mpr hbracket)
  have hid : δ*(S-δ)*(4*m-S)-S^3-(δ*(s-δ)*(4*m-s)-s^3)=
      (S-s)*(δ*(4*m+δ)-δ*(S+s)-(S^2+S*s+s^2)) := by ring
  have hbase : 0<δ*(s-δ)*(4*m-s)-s^3 := by norm_num [δ,s,m]
  have hpoly : 0<E*O*(4*m-S)-S^3 := by nlinarith only [hproduct',hdiff,hid,hbase]
  have hscale := mul_le_mul_of_nonneg_left hmu (by positivity : 0≤4*E*O)
  dsimp [S] at hpoly
  nlinarith only [hpoly,hscale]

end KuramotoCore.IdealStar

#print axioms KuramotoCore.IdealStar.mixed_numerator_negative
#print axioms KuramotoCore.IdealStar.parent_maxima_margin
