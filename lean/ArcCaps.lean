import ArcDefs

noncomputable section
namespace KuramotoCore.Round12.Arc

structure Caps (μ q1 q2 v : ℝ) : Prop where
  pos : 0 < v
  base : (2+c^2)-2*c*(4*μ-1)+rho*(3-4*μ)+q2*(a+2*c-rho)+2*q1*(a+2*c+rho) ≤ -(8/5)*v
  slope : -(2/3)*(1+q2) - 8*q1/81 ≤ -14*v

theorem cost_linear {μ q1 q2 v : ℝ} (h : Caps μ q1 q2 v) (P : Point) :
    P.cost μ q1 q2 ≤ v*(-(8/5) - 14*P.z^2) := by
  have hb := h.base
  have hs := mul_le_mul_of_nonneg_right h.slope (sq_nonneg P.z)
  unfold Point.cost Point.am Point.ap Point.Q Point.b
  unfold a at *
  linarith only [hb, hs]

theorem cost_bound {μ q1 q2 v : ℝ} (h : Caps μ q1 q2 v) (P : Point) (hP : P.Valid) :
    P.cost μ q1 q2 ≤ -(8/5)*v ∧ 9 ≤ P.ap ∧ 2 ≤ P.am := by
  have hz : (P.z)^2 ≤ 1 := by
    have hm : |P.z| ≤ 1 := by
      rw [Point.z, abs_div, abs_of_pos hP.pos, div_le_iff₀ hP.pos, one_mul]
      exact hP.sector
    simpa using pow_le_pow_left₀ (abs_nonneg _) hm 2
  refine ⟨(cost_linear h P).trans ?_, ?_, ?_⟩
  · linarith only [mul_nonneg h.pos.le (sq_nonneg P.z)]
  · unfold Point.ap Point.Q a c rho
    linarith only [hz]
  · unfold Point.am Point.Q a c rho
    linarith only [hz]

end KuramotoCore.Round12.Arc
end

#print axioms KuramotoCore.Round12.Arc.cost_bound

