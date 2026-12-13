import StrayTorqueNumerator

namespace KuramotoCore.Round12.IdealStar

/-- A far stray has a strictly negative ideal physical numerator under
compatible parent response weights and an explicit torque error tolerance.
The radial field may vanish or have either sign. -/
theorem far_stray_numerator_negative (μ E O x y d0 d1 A B a b η j δ : ℝ)
    (hE : 0<E) (hO : 0<O) (hd : 0<μ-E-O)
    (hxy : x^2+y^2=1) (hA : 0≤A ∧ A≤1) (hB : 0≤B ∧ B≤1)
    (huA : |d0|≤A) (hvB : |d1|≤B)
    (hcapA : A+|d0|≤2*E) (hcapB : B+|d1|≤2*O)
    (hμ : 1/2≤μ) (hdegree : μ≤A+B)
    (ha : 1/4≤a ∧ a≤1) (hb : 1/4≤b ∧ b≤1)
    (hη : 0<η) (hη1 : η≤1) (hj : 0<j) (hj1 : j≤1)
    (hjx : j≤x^2) (hjy : j≤y^2) (hδ : 0≤δ)
    (htorque : |y*d0-x*d1|≤δ) (hsmall : δ≤η*j^3/10000000)
    (hfirst : (a+b+η)*E^2≤4*b*O*(μ-E-O))
    (hsecond : (a+b+η)*O^2≤4*a*E*(μ-E-O)) :
    (x*d0+y*d1)*(a*x*d0+b*y*d1)-a*x^2*A^2-b*y^2*B^2≤-η*j^2/512 := by
  have hrow := mixed_row_weight_interval μ E O A B |d0| |d1| a b η hE hO hd
    (by linarith only [ha.1]) (by linarith only [hb.1]) hη.le
    (abs_nonneg d0) (abs_nonneg d1) huA hvB hcapA hcapB hdegree hfirst hsecond
  simp only [sq_abs] at hrow
  have hbounds := far_numerator_coordinate_bounds x y d0 d1 A B a b j δ hxy
    (huA.trans hA.2) (hvB.trans hB.2) hA hB (hμ.trans hdegree) ha hb
    hj.le hjx hjy hδ htorque
  dsimp only at hbounds
  exact far_numerator_from_bounds (d0^2+d1^2)
    ((x*d0+y*d1)*(a*x*d0+b*y*d1)-a*x^2*A^2-b*y^2*B^2)
    (a*d0^2*(d0^2+d1^2-A^2)+b*d1^2*(d0^2+d1^2-B^2))
    (d0^2*d1^2) j η δ (add_nonneg (sq_nonneg d0) (sq_nonneg d1))
    hj hj1 hη hη1 hδ hsmall hbounds.1 (by nlinarith only [hrow])
    hbounds.2.1 hbounds.2.2

end KuramotoCore.Round12.IdealStar

#print axioms KuramotoCore.Round12.IdealStar.far_stray_numerator_negative
