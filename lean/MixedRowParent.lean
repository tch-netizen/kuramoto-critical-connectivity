import MixedRowAnisotropic

namespace KuramotoCore.IdealStar

theorem parent_maxima_bounds {X0 X1 X2 X3 μ : ℝ}
    (hμ : 6929/10000≤μ)
    (_h0 : 0≤X0) (_h1 : 0≤X1) (_h2 : 0≤X2) (h3 : 0≤X3)
    (hsum : X0+X1+X2+X3=1)
    (h01 : μ≤X0+2*X1) (h03 : μ≤X0+2*X3)
    (h10 : μ≤X1+2*X0) (h12 : μ≤X1+2*X2)
    (h21 : μ≤X2+2*X1) (h23 : μ≤X2+2*X3)
    (h30 : μ≤X3+2*X0) (h32 : μ≤X3+2*X2) :
    0 < max X0 X2 ∧ 0 < max X1 X3 ∧
    max X0 X2≤1-μ ∧ max X1 X3≤1-μ ∧
    1/2≤max X0 X2+max X1 X3 ∧ max X0 X2+max X1 X3≤1-2*μ/3 := by
  have hE0 := le_max_left X0 X2
  have hE2 := le_max_right X0 X2
  have hO1 := le_max_left X1 X3
  have hO3 := le_max_right X1 X3
  have hEp : 0 < max X0 X2 := by
    by_contra hn
    have hE := le_of_not_gt hn
    linarith
  have hOp : 0 < max X1 X3 := by
    by_contra hn
    have hO := le_of_not_gt hn
    linarith
  have hEu : max X0 X2≤1-μ := max_le (by linarith) (by linarith)
  have hOu : max X1 X3≤1-μ := max_le (by linarith) (by linarith)
  refine ⟨hEp,hOp,hEu,hOu,by linarith,?_⟩
  rcases le_total X0 X2 with hE | hE <;> rcases le_total X1 X3 with hO | hO
  · rw [max_eq_right hE,max_eq_right hO]
    linarith
  · rw [max_eq_right hE,max_eq_left hO]
    linarith
  · rw [max_eq_left hE,max_eq_right hO]
    linarith
  · rw [max_eq_left hE,max_eq_left hO]
    linarith

theorem capacities_abs_torque {X0 X2 W0 W2 : ℝ}
    (h0 : 0≤W0) (h2 : 0≤W2) (hW0 : W0≤X0) (hW2 : W2≤X2) :
    |W0-W2|≤W0+W2 ∧ W0+W2+|W0-W2|≤2*max X0 X2 := by
  have hE0 := le_max_left X0 X2
  have hE2 := le_max_right X0 X2
  constructor
  · exact abs_le.mpr ⟨by linarith,by linarith⟩
  · have ha : |W0-W2|≤2*max X0 X2-(W0+W2) := abs_le.mpr ⟨by linarith,by linarith⟩
    linarith

theorem parent_row_mixed_negative {X0 X1 X2 X3 W0 W1 W2 W3 μ : ℝ}
    (hμ : 6929/10000≤μ)
    (h0 : 0≤X0) (h1 : 0≤X1) (h2 : 0≤X2) (h3 : 0≤X3)
    (hsum : X0+X1+X2+X3=1)
    (h01 : μ≤X0+2*X1) (h03 : μ≤X0+2*X3)
    (h10 : μ≤X1+2*X0) (h12 : μ≤X1+2*X2)
    (h21 : μ≤X2+2*X1) (h23 : μ≤X2+2*X3)
    (h30 : μ≤X3+2*X0) (h32 : μ≤X3+2*X2)
    (hW0 : 0≤W0 ∧ W0≤X0) (hW1 : 0≤W1 ∧ W1≤X1)
    (hW2 : 0≤W2 ∧ W2≤X2) (hW3 : 0≤W3 ∧ W3≤X3)
    (hu : W0≠W2) (hv : W1≠W3) (hd : μ≤W0+W1+W2+W3) :
    mixedNumerator (max X0 X2) (max X1 X3) |W0-W2| |W1-W3| (W0+W2) (W1+W3)<0 := by
  obtain ⟨hEp,hOp,hEu,hOu,hSl,hSu⟩ :=
    parent_maxima_bounds hμ h0 h1 h2 h3 hsum h01 h03 h10 h12 h21 h23 h30 h32
  obtain ⟨huA,hAu⟩ := capacities_abs_torque hW0.1 hW2.1 hW0.2 hW2.2
  obtain ⟨hvB,hBv⟩ := capacities_abs_torque hW1.1 hW3.1 hW1.2 hW3.2
  apply mixed_numerator_negative (μ:=μ) hEp hOp (abs_pos.mpr (sub_ne_zero.mpr hu))
    (abs_pos.mpr (sub_ne_zero.mpr hv)) huA hvB hAu hBv (by linarith only [hd])
  exact parent_maxima_margin hμ hEp hOp hEu hOu hSl hSu

end KuramotoCore.IdealStar

#print axioms KuramotoCore.IdealStar.parent_maxima_bounds
#print axioms KuramotoCore.IdealStar.parent_row_mixed_negative
