import DenseConnectivity
import DenseMoments
import MissingNeighbors
import PositiveProjection

namespace KuramotoCore

/-- An end-to-end physical graph bound, deliberately weaker than prior informal bounds. -/
theorem localMinimum_synchronous_four_fifths {n : ℕ} (hn : 2 ≤ n) (G : Graph n)
    (hG : (4 / 5 : ℝ) ≤ connectivity G) {θ : Phase n} (h : IsLocalMinimum G θ) :
    Synchronous θ := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hden : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
  have hmin : (4 / 5 : ℝ) * ((n : ℝ) - 1) ≤ (minimumDegree G : ℝ) := by
    have hh := (le_div_iff₀ hden).mp hG
    simpa only [connectivity, hcast] using hh
  let q : ℝ := (n : ℝ) / 5
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hmiss : ∀ i, missingCount G i ≤ q := by
    intro i
    have hm : minimumDegree G ≤ G.degree i := by
      change G.minDegree ≤ G.degree i
      exact G.minDegree_le_degree i
    have hmR : (minimumDegree G : ℝ) ≤ (G.degree i : ℝ) := by exact_mod_cast hm
    have he := degree_add_missingCount G i
    dsimp [q]
    linarith
  have hmom := localMinimum_orderNormSq_lower G h q (by
    intro i
    rw [← missingCount_eq_sum]
    exact hmiss i)
  have hgap : 2 * q ^ 2 < orderNormSq θ := by
    dsimp [q] at *
    nlinarith [sq_pos_of_pos hnR]
  have hpos := positive_projection_of_order_bound G h q hq hmiss hgap
  exact synchronous_of_positive_projection G
    (preconnected_of_connectivity_four_fifths hn G hG) θ (cosOrder θ) (sinOrder θ)
    hpos (fun i => (localMinimum_vertex_conditions G h i).1)

theorem universalSynchronization_four_fifths : UniversalSynchronization (4 / 5 : ℝ) := by
  intro n hn G hG θ hθ
  exact localMinimum_synchronous_four_fifths hn G hG hθ

#print axioms localMinimum_synchronous_four_fifths
#print axioms universalSynchronization_four_fifths

end KuramotoCore
