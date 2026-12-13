import LowMomentRows
import LowMomentAlgebra

namespace KuramotoCore

/-- The nonsynchronous branch at at most n/4 missing neighbors has zero first moment. -/
theorem localMinimum_first_moment_zero {n : ℕ} (hn : 0 < n) (G : Graph n)
    (hG : G.Preconnected) {θ : Phase n} (h : IsLocalMinimum G θ)
    (hns : ¬ Synchronous θ) (hmiss : ∀ i, missingCount G i ≤ (n : ℝ)/4) :
    orderNormSq θ = 0 := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : (0 : ℝ) ≤ (n : ℝ)/4 := by positivity
  have hsmall0 : orderNormSq θ ≤ ((n : ℝ)/4)^2 := by
    by_contra hh
    have hp := positive_projection_of_disk_bound G h ((n : ℝ)/4) hq hmiss (lt_of_not_ge hh)
    exact hns (synchronous_of_positive_projection G hG θ (cosOrder θ) (sinOrder θ)
      hp (fun i => (localMinimum_vertex_conditions G h i).1))
  have hsmall : orderNormSq θ ≤ (n : ℝ)^2/16 := by nlinarith
  let B : ℝ := ∑ i : Fin n, missingAbsCos G θ i
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ => missingAbsCos_nonneg G θ i)
  have hlo := missingProjective_lower G θ
  have hup := localMinimum_missingProjective_upper G h
  have hy := secondNorm_sq θ
  have hlinear : (n : ℝ)^2 - 2*orderNormSq θ + secondNorm θ ^2 ≤ 4*B := by
    dsimp [B]
    nlinarith
  have hrows := localMinimum_global_row_bound G h ((n : ℝ)/4) hq hmiss
  have htrans := mul_le_mul_of_nonneg_left (transverse_square_sum_lower θ)
    (show (0 : ℝ) ≤ n from Nat.cast_nonneg n)
  have hquadratic : B^2 ≤ (n : ℝ)^4/16 -
      (n : ℝ)*orderNormSq θ*((n : ℝ)-secondNorm θ)/2 := by
    dsimp [B]
    nlinarith
  exact lowMoment_zero (n : ℝ) (orderNormSq θ) (secondNorm θ) B hnR
    (orderNormSq_nonneg θ) (secondNorm_nonneg θ) hB hsmall hlinear hquadratic

/-- Finite graph normalization makes the quarter missing-neighbor bound strict. -/
theorem localMinimum_synchronous_three_quarters {n : ℕ} (hn : 2 ≤ n) (G : Graph n)
    (hG : (3 / 4 : ℝ) ≤ connectivity G) {θ : Phase n} (h : IsLocalMinimum G θ) :
    Synchronous θ := by
  classical
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hden : (0 : ℝ) < ((n-1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < n-1 by omega)
  have hcast : ((n-1 : ℕ) : ℝ) = (n : ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
  have hmin : (3/4 : ℝ)*((n : ℝ)-1) ≤ (minimumDegree G : ℝ) := by
    have hh := (le_div_iff₀ hden).mp hG
    simpa only [connectivity, hcast] using hh
  have hdegree : (n : ℝ) < 2*((minimumDegree G : ℝ)+1) := by linarith
  have hpre : G.Preconnected := by
    apply preconnected_of_minDegree G
    change n < 2*(minimumDegree G+1)
    exact_mod_cast hdegree
  let q : ℝ := ((n : ℝ)-1)/4
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hmiss : ∀ i, missingCount G i ≤ q := by
    intro i
    have hm : minimumDegree G ≤ G.degree i := G.minDegree_le_degree i
    have hmR : (minimumDegree G : ℝ) ≤ (G.degree i : ℝ) := by exact_mod_cast hm
    have he := degree_add_missingCount G i
    dsimp [q]
    linarith
  by_contra hns
  have hzero := localMinimum_first_moment_zero (by omega : 0 < n) G hpre h hns (by
    intro i
    have hh := hmiss i
    dsimp [q] at hh
    linarith)
  have hmom := localMinimum_orderNormSq_lower G h q (by
    intro i
    rw [← missingCount_eq_sum]
    exact hmiss i)
  rw [hzero] at hmom
  dsimp [q] at hmom
  nlinarith

theorem universalSynchronization_three_quarters : UniversalSynchronization (3 / 4 : ℝ) := by
  intro n hn G hG θ hθ
  exact localMinimum_synchronous_three_quarters hn G hG hθ

#print axioms localMinimum_first_moment_zero
#print axioms localMinimum_synchronous_three_quarters
#print axioms universalSynchronization_three_quarters

end KuramotoCore
