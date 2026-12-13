import WeakTangentPrices

namespace KuramotoCore.QuarterKernel.WeakTangent

theorem shifted_young (h s x y : ℝ) (hs : |s|≤360*h) :
    (13/10)*(x+w*y)^2 ≤ G/w*(x+w*y)^2+s*(y^2-x^2/w^2)+130000*h^2*(x^2+y^2) := by
  have hw := w_pos
  have h1 : 1≤w := by linarith only [w_box.1]
  have hh : 0≤360*h := (abs_nonneg s).trans hs
  have hx : |x/w|≤|x| := by
    rw [abs_div,abs_of_pos hw,div_le_iff₀ hw]
    exact le_mul_of_one_le_right (abs_nonneg _) h1
  have hy : |(y-x/w)/w|≤|x|+|y| := by
    rw [abs_div,abs_of_pos hw,div_le_iff₀ hw]
    exact (abs_sub _ _).trans ((by linarith only [hx] : |y|+|x/w|≤|x|+|y|).trans
      (le_mul_of_one_le_right (by positivity) h1))
  have hs1 : |s*((y-x/w)/w)|≤360*h*(|x|+|y|) := by
    rw [abs_mul]
    exact mul_le_mul hs hy (abs_nonneg _) hh
  have hs2 : (s*((y-x/w)/w))^2≤(360*h*(|x|+|y|))^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hs1 2
  have hs3 : (|x|+|y|)^2≤2*(x^2+y^2) := by
    linarith only [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
  have hb := mul_le_mul_of_nonneg_left hs3 (sq_nonneg (360*h))
  rw [mul_pow] at hs2
  have he : s*(y^2-x^2/w^2)=(s*((y-x/w)/w))*(x+w*y) := by
    field_simp
    ring
  have hg : 18/10≤G/w := by linarith only [Gw_box.1]
  rw [he]
  linarith only [hs2,hb,mul_le_mul_of_nonneg_right hg (sq_nonneg (x+w*y)),
    mul_nonneg (sq_nonneg h) (add_nonneg (sq_nonneg x) (sq_nonneg y)),
    sq_nonneg ((s*((y-x/w)/w))+(x+w*y))]

theorem active_price (h s p l x y : ℝ) (hs : |s|≤360*h)
    (hp : p-l=price0-s/w^2) :
    2*(x-y)*(g0*x-g1*y)+l*x^2+(13/10)*(x+w*y)^2 ≤
      p*x^2+(price1+s)*y^2+130000*h^2*(x^2+y^2) := by
  have hw := w_pos
  have he : p*x^2+(price1+s)*y^2-(2*(x-y)*(g0*x-g1*y)+l*x^2) =
      G/w*(x+w*y)^2+s*(y^2-x^2/w^2) := by
    rw [show p=price0-s/w^2+l by linarith only [hp]]
    unfold price0 price1 G
    field_simp
    ring
  linarith only [he,shifted_young h s x y hs]

theorem inactive_price (s x y : ℝ) (hs : -1/100≤s) :
    2*(x-y)*(g2*x-g1p*y)+(1/5)*(x^2+y^2)≤11*x^2+(price1+s)*y^2 := by
  have hp : 0≤Gp := by linarith only [Gp_box.1]
  have hx : (100/61)*Gp≤11-2*g2-1/5 := by
    unfold g2
    linarith only [K2_box.2,Gp_box.2]
  have hy : (61/100)*Gp≤price1+s-2*g1p-1/5 := by
    linarith only [hs,g1p_box.2,Gp_box.2,price1_box.1]
  have hq := mul_nonneg hp (sq_nonneg (x+(61/100)*y))
  have h1 := mul_le_mul_of_nonneg_right hx (sq_nonneg x)
  have h2 := mul_le_mul_of_nonneg_right hy (sq_nonneg y)
  unfold Gp at hq h1 h2
  linarith only [hq,h1,h2]

end KuramotoCore.QuarterKernel.WeakTangent

#print axioms KuramotoCore.QuarterKernel.WeakTangent.active_price
#print axioms KuramotoCore.QuarterKernel.WeakTangent.inactive_price
