import WeakTangentDebt
import WeakTangentYoung

namespace KuramotoCore.QuarterKernel.WeakTangent

/-- Missing edges are paid for by endpoint prices. The remaining nonnegative
quadratic detects the active profile ratio on the two central interfaces. -/
theorem missing_price (m : Fin 4→ℝ) (hm : shift m≤1/10^30) (i : Fin 4) (x y : ℝ) :
    missingQuadratic m i x y+(if i=0 ∨ i=3 then (13/10:ℝ) else 1/5)*missingDebt i x y ≤
      price m i*x^2+price m (i+1)*y^2+130000*(shift m)^2*(x^2+y^2) := by
  have hw := w_pos
  have h1 := faceShift_bound m 1 (by decide)
  have h3 := faceShift_bound m 3 (by decide)
  have hq : 0≤130000*(shift m)^2*(x^2+y^2) := by positivity
  fin_cases i
  · have he : price m 0-ell m 0=price0-faceShift m 1/w^2 := by
      change price0-(faceShift m 1+faceShift m 3)/(2*w^2)-
        (faceShift m 1-faceShift m 3)/(2*w^2)=_
      field_simp
      ring
    have hp := active_price (shift m) _ _ _ x y h1 he
    change 2*(x-y)*(g0*x-g1*y)+ell m 0*x^2-0*y^2+(13/10)*(x+w*y)^2≤
      price m 0*x^2+(price1+faceShift m 1)*y^2+130000*(shift m)^2*(x^2+y^2)
    linarith only [hp]
  · have hp := inactive_price (faceShift m 1) y x
      (by linarith only [(abs_le.mp h1).1,hm])
    change 2*(x-y)*(g1p*x-g2*y)+0*x^2-0*y^2+(1/5)*(x^2+y^2)≤
      (price1+faceShift m 1)*x^2+11*y^2+130000*(shift m)^2*(x^2+y^2)
    linarith only [hp,hq]
  · have hp := inactive_price (faceShift m 3) x y
      (by linarith only [(abs_le.mp h3).1,hm])
    change 2*(x-y)*(g2*x-g1p*y)+0*x^2-0*y^2+(1/5)*(x^2+y^2)≤
      11*x^2+(price1+faceShift m 3)*y^2+130000*(shift m)^2*(x^2+y^2)
    linarith only [hp,hq]
  · have he : price m 0-(-ell m 0)=price0-faceShift m 3/w^2 := by
      change price0-(faceShift m 1+faceShift m 3)/(2*w^2)-
        (-((faceShift m 1-faceShift m 3)/(2*w^2)))=_
      field_simp
      ring
    have hp := active_price (shift m) _ _ _ y x h3 he
    change 2*(x-y)*(g1*x-g0*y)+0*x^2-ell m 0*y^2+(13/10)*(y+w*x)^2≤
      (price1+faceShift m 3)*x^2+price m 0*y^2+130000*(shift m)^2*(x^2+y^2)
    linarith only [hp]

end KuramotoCore.QuarterKernel.WeakTangent

#print axioms KuramotoCore.QuarterKernel.WeakTangent.missing_price
