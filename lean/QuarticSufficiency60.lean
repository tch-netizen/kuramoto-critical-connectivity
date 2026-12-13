import QuarticMatrices60
import QuarticRemainder60
import QuarticAggregationCompress

namespace KuramotoCore.Round12.Quartic.R60

/-- The only remaining input is an inequality between two explicit integer
    lists of coefficients, independent of the graph and of its size. -/
theorem fourth_lower_of_residue (hr : Dominates gramBundle proposed60)
    {n : ℕ} (hn : 0<n) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (hns : ¬ Synchronous θ)
    (hdeg : (6929/10000:ℝ)*(n:ℝ)≤(minimumDegree G:ℝ)+1) :
    (3/5:ℝ)*(n:ℝ)<Real.sqrt (orderNormSq (fun x=>4*θ x)) := by
  classical
  by_contra! he
  have hb := box_of_fourth hn G h hns hdeg he
  have hd (i : Fin n) : (6929/10000:ℝ)*(n:ℝ)≤(G.degree i:ℝ)+1 := by
    have hu : minimumDegree G≤G.degree i := G.minDegree_le_degree i
    exact hdeg.trans (add_le_add_right (by exact_mod_cast hu : (minimumDegree G:ℝ)≤(G.degree i:ℝ)) 1)
  have ht : 0≤eval (rawEval G θ) (gramBundle ++ scalar) := by
    rw [eval_append]
    exact add_nonneg (matrices_nonneg hn G h hd hb) (scalar_bound hn G h hd hb)
  exact (not_lt_of_ge ht) ((hr.append (Dominates.refl scalar)).lt_zero
    residual_negative (value_abs hn G θ) (value_const hn G θ))

end KuramotoCore.Round12.Quartic.R60

#print axioms KuramotoCore.Round12.Quartic.R60.fourth_lower_of_residue
