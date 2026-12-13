import StrayFarNumerator

namespace KuramotoCore.Round12.IdealStar

private theorem square_le_of_abs_le (r s : ℝ) (h : |r|≤|s|) : r^2≤s^2 := by
  have hh := mul_le_mul h h (abs_nonneg r) (abs_nonneg s)
  nlinarith only [hh,sq_abs r,sq_abs s]

private theorem abs_le_one_of_square (r : ℝ) (h : r^2≤1) : |r|≤1 := by
  apply abs_le.mpr
  constructor
  · nlinarith [sq_nonneg (r+1)]
  · nlinarith [sq_nonneg (r-1)]

private theorem abs_mul_unit (r s : ℝ) (hr : |r|≤1) (hs : |s|≤1) : |r*s|≤1 := by
  rw [abs_mul]
  have hh := mul_le_mul hr hs (abs_nonneg s) (by norm_num : (0 : ℝ)≤1)
  nlinarith only [hh]

set_option maxHeartbeats 2000000

/-- The torque defect controls the Cartesian discrepancy without dividing by
the radial field. These estimates include the zero-radial case. -/
theorem far_numerator_coordinate_bounds (x y d0 d1 A B a b j δ : ℝ)
    (hxy : x^2+y^2=1) (hd0 : |d0|≤1) (hd1 : |d1|≤1)
    (hA : 0≤A ∧ A≤1) (hB : 0≤B ∧ B≤1) (hdegree : 1/2≤A+B)
    (ha : 1/4≤a ∧ a≤1) (hb : 1/4≤b ∧ b≤1)
    (hj : 0≤j) (hjx : j≤x^2) (hjy : j≤y^2)
    (hδ : 0≤δ) (htorque : |y*d0-x*d1|≤δ) :
    let z := d0^2+d1^2
    let R := x*d0+y*d1
    let P := R*(a*x*d0+b*y*d1)-a*x^2*A^2-b*y^2*B^2
    let F := a*d0^2*(z-A^2)+b*d1^2*(z-B^2)
    P≤2*z-j/32 ∧ z*P≤F+14*δ ∧ z^2*j/2≤d0^2*d1^2+15*δ := by
  dsimp only
  let z := d0^2+d1^2
  let R := x*d0+y*d1
  let T := y*d0-x*d1
  let C := a*x*d0+b*y*d1
  let P := R*C-a*x^2*A^2-b*y^2*B^2
  let F := a*d0^2*(z-A^2)+b*d1^2*(z-B^2)
  let Z := d0^2-z*x^2
  change P≤2*z-j/32 ∧ z*P≤F+14*δ ∧ z^2*j/2≤d0^2*d1^2+15*δ
  have hx2 : x^2≤1 := by nlinarith only [hxy,sq_nonneg y]
  have hy2 : y^2≤1 := by nlinarith only [hxy,sq_nonneg x]
  have hx := abs_le_one_of_square x hx2
  have hy := abs_le_one_of_square y hy2
  have hd02 : d0^2≤1 := by simpa only [one_pow] using square_le_of_abs_le d0 1 (by simpa using hd0)
  have hd12 : d1^2≤1 := by simpa only [one_pow] using square_le_of_abs_le d1 1 (by simpa using hd1)
  have hz0 : 0≤z := add_nonneg (sq_nonneg d0) (sq_nonneg d1)
  have hz2 : z≤2 := by dsimp only [z];linarith only [hd02,hd12]
  have ha0 : 0≤a := by linarith only [ha.1]
  have hb0 : 0≤b := by linarith only [hb.1]
  have haa : |a|≤1 := by simpa only [abs_of_nonneg ha0] using ha.2
  have hba : |b|≤1 := by simpa only [abs_of_nonneg hb0] using hb.2
  have hAa : |A|≤1 := by simpa only [abs_of_nonneg hA.1] using hA.2
  have hBa : |B|≤1 := by simpa only [abs_of_nonneg hB.1] using hB.2
  have hA2 : A^2≤1 := by simpa only [one_pow] using square_le_of_abs_le A 1 (by simpa using hAa)
  have hB2 : B^2≤1 := by simpa only [one_pow] using square_le_of_abs_le B 1 (by simpa using hBa)
  have hR2 : R^2≤z := by
    have he : R^2+T^2=(x^2+y^2)*(d0^2+d1^2) := by dsimp only [R,T];ring
    rw [hxy,one_mul] at he
    change R^2≤d0^2+d1^2
    nlinarith only [he,sq_nonneg T]
  have hpabs : |a*x*d0|≤|d0| := by
    rw [abs_mul]
    have hh := mul_le_mul_of_nonneg_right (abs_mul_unit a x haa hx) (abs_nonneg d0)
    simpa only [one_mul] using hh
  have hqabs : |b*y*d1|≤|d1| := by
    rw [abs_mul]
    have hh := mul_le_mul_of_nonneg_right (abs_mul_unit b y hba hy) (abs_nonneg d1)
    simpa only [one_mul] using hh
  have hp2 := square_le_of_abs_le (a*x*d0) d0 hpabs
  have hq2 := square_le_of_abs_le (b*y*d1) d1 hqabs
  have hC2 : C^2≤2*z := by
    dsimp only [C,z]
    nlinarith only [hp2,hq2,sq_nonneg (a*x*d0-b*y*d1)]
  have hRC : R*C≤2*z := by nlinarith only [hR2,hC2,sq_nonneg (R-C),hz0]
  have hAcoef : j/4≤a*x^2 := by
    have hh := mul_le_mul ha.1 hjx hj ha0
    nlinarith only [hh]
  have hBcoef : j/4≤b*y^2 := by
    have hh := mul_le_mul hb.1 hjy hj hb0
    nlinarith only [hh]
  have hAs := mul_le_mul_of_nonneg_right hAcoef (sq_nonneg A)
  have hBs := mul_le_mul_of_nonneg_right hBcoef (sq_nonneg B)
  have hABsq : 1/8≤A^2+B^2 := by
    have hh := mul_nonneg (show 0≤A+B-1/2 by linarith only [hdegree])
      (show 0≤A+B+1/2 by linarith only [hA.1,hB.1])
    nlinarith only [hh,sq_nonneg (A-B)]
  have hABj := mul_le_mul_of_nonneg_left hABsq (show 0≤j/4 by positivity)
  have hS : j/32≤a*x^2*A^2+b*y^2*B^2 := by nlinarith only [hAs,hBs,hABj]
  have hsmallradial : P≤2*z-j/32 := by
    calc
      P = R*C-(a*x^2*A^2+b*y^2*B^2) := by dsimp only [P];ring
      _ ≤ 2*z-j/32 := sub_le_sub hRC hS
  have hZid : Z=T*(d0*y+d1*x) := by
    dsimp only [Z,z,T]
    linear_combination -d0^2*hxy
  have hsumabs : |d0*y+d1*x|≤2 := by
    exact (abs_add _ _).trans (by linarith only [abs_mul_unit d0 y hd0 hy,abs_mul_unit d1 x hd1 hx])
  have hZabs : |Z|≤2*δ := by
    rw [hZid,abs_mul]
    have hh := mul_le_mul htorque hsumabs (abs_nonneg (d0*y+d1*x)) hδ
    nlinarith only [hh]
  have hlinabs : |-a*d0*y+b*d1*x|≤2 := by
    have hp := abs_mul_unit (a*d0) y (abs_mul_unit a d0 haa hd0) hy
    have hq := abs_mul_unit (b*d1) x (abs_mul_unit b d1 hba hd1) hx
    have hh := abs_add (-a*d0*y) (b*d1*x)
    have he : |-a*d0*y|=|a*d0*y| := by rw [show -a*d0*y= -(a*d0*y) by ring,abs_neg]
    rw [he] at hh
    linarith only [hh,hp,hq]
  have hcoefabs : |a*A^2-b*B^2|≤2 := by
    have hAA := mul_le_mul_of_nonneg_left hA2 ha0
    have hBB := mul_le_mul_of_nonneg_left hB2 hb0
    have hp := mul_nonneg ha0 (sq_nonneg A)
    have hq := mul_nonneg hb0 (sq_nonneg B)
    apply abs_le.mpr
    constructor <;> nlinarith only [hAA,hBB,hp,hq,ha.2,hb.2]
  have hid : z*P-F=T*z*(-a*d0*y+b*d1*x)+Z*(a*A^2-b*B^2) := by
    dsimp only [z,P,R,C,F,T,Z]
    linear_combination (d0^2+d1^2)*(a*d0^2+b*d1^2-b*B^2)*hxy
  have hterm0 : |T*z*(-a*d0*y+b*d1*x)|≤4*δ := by
    rw [abs_mul,abs_mul,abs_of_nonneg hz0]
    have h0 := mul_le_mul htorque hz2 hz0 hδ
    have h1 := mul_le_mul h0 hlinabs (abs_nonneg _) (by positivity : (0 : ℝ)≤δ*2)
    nlinarith only [h1]
  have hterm1 : |Z*(a*A^2-b*B^2)|≤4*δ := by
    rw [abs_mul]
    have hh := mul_le_mul hZabs hcoefabs (abs_nonneg _) (by positivity : (0 : ℝ)≤2*δ)
    nlinarith only [hh]
  have hidentity : z*P≤F+14*δ := by
    have hh : |z*P-F|≤8*δ := by rw [hid];exact (abs_add _ _).trans (by linarith only [hterm0,hterm1])
    have hupp := (abs_le.mp hh).2
    linarith only [hupp,hδ]
  have hzxx0 : 0≤z*x^2 := mul_nonneg hz0 (sq_nonneg x)
  have hzxx2 : z*x^2≤2 := by
    have hh := mul_le_mul hz2 hx2 (sq_nonneg x) (by norm_num : (0 : ℝ)≤2)
    nlinarith only [hh]
  have hfactor : |d1^2-z*x^2|≤3 := by
    apply abs_le.mpr
    constructor <;> nlinarith only [hzxx0,hzxx2,hd12,sq_nonneg d1]
  have hprodid : d0^2*d1^2-z^2*x^2*y^2=Z*(d1^2-z*x^2) := by
    dsimp only [Z,z]
    linear_combination -(d0^2+d1^2)^2*x^2*hxy
  have hprodabs : |d0^2*d1^2-z^2*x^2*y^2|≤6*δ := by
    rw [hprodid,abs_mul]
    have hh := mul_le_mul hZabs hfactor (abs_nonneg _) (by positivity : (0 : ℝ)≤2*δ)
    nlinarith only [hh]
  have hjhalf : j≤1/2 := by linarith only [hjx,hjy,hxy]
  have hxyj : j/2≤x^2*y^2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hjx) (sub_nonneg.mpr hjy)
    have hjp := mul_nonneg hj (show 0≤1/2-j by linarith only [hjhalf])
    have he := congrArg (fun v : ℝ=>j*v) hxy
    dsimp only at he
    nlinarith only [hh,hjp,he]
  have hprodlower := mul_le_mul_of_nonneg_left hxyj (sq_nonneg z)
  have hproduct : z^2*j/2≤d0^2*d1^2+15*δ := by
    have hlo := (abs_le.mp hprodabs).1
    have hupp : z^2*x^2*y^2≤d0^2*d1^2+6*δ := by linarith only [hlo]
    calc
      z^2*j/2 = z^2*(j/2) := by ring
      _ ≤ z^2*(x^2*y^2) := hprodlower
      _ = z^2*x^2*y^2 := by ring
      _ ≤ d0^2*d1^2+6*δ := hupp
      _ ≤ d0^2*d1^2+15*δ := by linarith only [hδ]
  exact ⟨hsmallradial,hidentity,hproduct⟩

end KuramotoCore.Round12.IdealStar

#print axioms KuramotoCore.Round12.IdealStar.far_numerator_coordinate_bounds
