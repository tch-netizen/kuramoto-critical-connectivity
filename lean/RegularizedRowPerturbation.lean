import WeakStrayBridge
import StrayMultiplierInterval

noncomputable section

namespace KuramotoCore.Round12.WeakStray

theorem square_difference_bound (x y N E : ℝ) (_hN : 0≤N) (hE : 0≤E)
    (hx : |x|≤N) (hy : |y|≤N) (hxy : |x-y|≤E) :
    |x^2-y^2|≤2*N*E := by
  rw [show x^2-y^2=(x-y)*(x+y) by ring,abs_mul]
  have hs : |x+y|≤2*N := by linarith only [abs_add x y,hx,hy]
  have hh := mul_le_mul hxy hs (abs_nonneg _) hE
  nlinarith only [hh]

/-- Both denominators are protected by a positive reserve. The comparison
does not invert a possibly zero local field. -/
theorem regularized_square_error (x y d e N Eu Ed reserve : ℝ)
    (hreserve : 0<reserve) (hd : reserve≤d) (he : reserve≤e) (hN : 0≤N)
    (hEu : 0≤Eu) (hEd : 0≤Ed) (hx : |x|≤N) (hy : |y|≤N)
    (hxy : |x-y|≤Eu) (hde : |d-e|≤Ed) :
    |x^2/d-y^2/e|≤2*N*Eu/reserve+N^2*Ed/reserve^2 := by
  have hd0 : 0<d := hreserve.trans_le hd
  have he0 : 0<e := hreserve.trans_le he
  have hp0 : 0<d*e := mul_pos hd0 he0
  have hreserve2 : 0<reserve^2 := sq_pos_of_pos hreserve
  have hp : reserve^2≤d*e := by
    nlinarith only [mul_le_mul hd he hreserve.le hd0.le]
  have hsq : y^2≤N^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy) (add_nonneg (abs_nonneg y) hN),sq_abs y]
  have hnum : |x^2-y^2|≤2*N*Eu := square_difference_bound x y N Eu hN hEu hx hy hxy
  have hb1 : |(x^2-y^2)/d|≤2*N*Eu/reserve := by
    rw [abs_div,abs_of_pos hd0]
    exact (div_le_div_of_nonneg_right hnum hd0.le).trans
      (div_le_div_of_nonneg_left (by positivity) hreserve hd)
  have hb2 : |y^2*(e-d)/(d*e)|≤N^2*Ed/reserve^2 := by
    rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg y),abs_of_pos hp0,abs_sub_comm e d]
    have hn := mul_le_mul hsq hde (abs_nonneg _) (sq_nonneg N)
    exact (div_le_div_of_nonneg_right hn hp0.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg N) hEd) hreserve2 hp)
  have hid : x^2/d-y^2/e=(x^2-y^2)/d+y^2*(e-d)/(d*e) := by
    field_simp
    ring
  rw [hid]
  exact (abs_add _ _).trans (add_le_add hb1 hb2)

def rowCost (a b C X Y D : ℝ) : ℝ := C-a*X^2/D-b*Y^2/D

theorem regularized_row_error (a b C C0 X X0 Y Y0 H R β N Eu Eh Ec reserve : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hH : 0≤H) (hR : 0≤R) (hβ : 0≤β)
    (hN : 0≤N) (hEu : 0≤Eu) (hEh : 0≤Eh) (_hEc : 0≤Ec) (hreserve : 0<reserve)
    (hX : |X|≤N) (hX0 : |X0|≤N) (hY : |Y|≤N) (hY0 : |Y0|≤N)
    (hXX : |X-X0|≤Eu) (hYY : |Y-Y0|≤Eu) (hHR : |H-R|≤Eh)
    (hCC : |C-C0|≤Ec) :
    rowCost a b C X Y (H+β+reserve)≤rowCost a b C0 X0 Y0 (R+reserve)+
      Ec+2*N*(a+b)*Eu/reserve+(a+b)*N^2*(Eh+β)/reserve^2 := by
  have hden : |(H+β+reserve)-(R+reserve)|≤Eh+β := by
    have hh := abs_add (H-R) β
    rw [abs_of_nonneg hβ] at hh
    have hid : (H+β+reserve)-(R+reserve)=(H-R)+β := by ring
    rw [hid]
    linarith only [hh,hHR]
  have hEd : 0≤Eh+β := add_nonneg hEh hβ
  have hd : reserve≤H+β+reserve := by linarith only [hH,hβ]
  have he : reserve≤R+reserve := by linarith only [hR]
  have hxp := regularized_square_error X X0 (H+β+reserve) (R+reserve) N Eu (Eh+β) reserve
    hreserve hd he hN hEu hEd hX hX0 hXX hden
  have hyp := regularized_square_error Y Y0 (H+β+reserve) (R+reserve) N Eu (Eh+β) reserve
    hreserve hd he hN hEu hEd hY hY0 hYY hden
  have hxl := (abs_le.mp hxp).1
  have hyl := (abs_le.mp hyp).1
  have hc := (abs_le.mp hCC).2
  have hax := mul_le_mul_of_nonneg_left hxl ha
  have hby := mul_le_mul_of_nonneg_left hyl hb
  unfold rowCost
  have hid : Ec+2*N*(a+b)*Eu/reserve+(a+b)*N^2*(Eh+β)/reserve^2=
      Ec+(a+b)*(2*N*Eu/reserve+N^2*(Eh+β)/reserve^2) := by ring
  simp only [div_eq_mul_inv] at hax hby hid ⊢
  nlinarith only [hax,hby,hc,hid]

/-- A specified far-angle margin persists after the full finite row errors.
The margin, reserve, and error budget remain explicit. -/
theorem regularized_far_margin (a b C C0 X X0 Y Y0 H R β N Eu Eh Ec reserve γ s : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hH : 0≤H) (hR : 0≤R) (hβ : 0≤β)
    (hN : 0≤N) (hEu : 0≤Eu) (hEh : 0≤Eh) (hEc : 0≤Ec) (hreserve : 0<reserve)
    (hX : |X|≤N) (hX0 : |X0|≤N) (hY : |Y|≤N) (hY0 : |Y0|≤N)
    (hXX : |X-X0|≤Eu) (hYY : |Y-Y0|≤Eu) (hHR : |H-R|≤Eh)
    (hCC : |C-C0|≤Ec)
    (hideal : rowCost a b C0 X0 Y0 (R+reserve)≤-γ*s)
    (herr : Ec+2*N*(a+b)*Eu/reserve+(a+b)*N^2*(Eh+β)/reserve^2≤γ*s/2) :
    rowCost a b C X Y (H+β+reserve)≤-γ*s/2 := by
  have hh := regularized_row_error a b C C0 X X0 Y Y0 H R β N Eu Eh Ec reserve
    ha hb hH hR hβ hN hEu hEh hEc hreserve hX hX0 hY hY0 hXX hYY hHR hCC
  linarith only [hh,hideal,herr]

end KuramotoCore.Round12.WeakStray

end

#print axioms KuramotoCore.Round12.WeakStray.regularized_row_error
#print axioms KuramotoCore.Round12.WeakStray.regularized_far_margin

