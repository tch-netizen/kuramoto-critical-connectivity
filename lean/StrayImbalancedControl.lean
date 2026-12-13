import S7Algebra

namespace KuramotoCore.IdealStar

/-- Exact single-row feasibility control. The four capacities are
(3/10,1/5,3/10,1/5). This is not an equilibrium or local-minimum graph witness. -/
theorem imbalanced_star_rational_control :
    let W0 : ℝ := 3/10
    let W1 : ℝ := 1/5
    let W2 : ℝ := 0
    let W3 : ℝ := 1/5-40/13333
    let c : ℝ := 39999/40001
    let s : ℝ := 400/40001
    let r : ℝ := 40001/133330
    0 ≤ W0 ∧ W0 ≤ 3/10 ∧ 0 ≤ W1 ∧ W1 ≤ 1/5 ∧
    0 ≤ W2 ∧ W2 ≤ 3/10 ∧ 0 ≤ W3 ∧ W3 ≤ 1/5 ∧
    0 < c ∧ 0 < s ∧ 0 < r ∧ c^2+s^2=1 ∧
    W0-W2=r*c ∧ W1-W3=r*s ∧
    (6969/10000 : ℝ) < W0+W1+W2+W3 ∧
    (W0+W2)^2*c^2+(W1+W3)^2*s^2 < r^2 := by
  norm_num

theorem imbalanced_star_degree_above_s7_candidate {q : ℝ}
    (hq : 0 < q) (hz : S7Algebra.polynomial q=0) :
    S7Algebra.candidateValue q < (3/10 : ℝ)+1/5+0+(1/5-40/13333) := by
  have hh := (S7Algebra.candidateValue_bounds hq hz).2
  linarith only [hh]

end KuramotoCore.IdealStar

#print axioms KuramotoCore.IdealStar.imbalanced_star_rational_control
#print axioms KuramotoCore.IdealStar.imbalanced_star_degree_above_s7_candidate
