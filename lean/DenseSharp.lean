import DenseSynchronization

namespace KuramotoCore

/-- A parameterized physical synchronization criterion in terms of missing
nonself neighbors. The strict scalar inequality is a sufficient condition. -/
theorem synchronous_of_missingCount_bound {n : ℕ} (G : Graph n)
    [DecidableRel G.Adj] (hG : G.Preconnected) {θ : Phase n}
    (h : IsLocalMinimum G θ) (q : ℝ) (hq : 0 ≤ q)
    (hmiss : ∀ i, missingCount G i ≤ q)
    (hgap : 2*q^2 + 2*(n : ℝ)*q < (n : ℝ)^2/2) : Synchronous θ := by
  have hmom := localMinimum_orderNormSq_lower G h q (by
    intro i
    rw [← missingCount_eq_sum]
    exact hmiss i)
  have hr : 2*q^2 < orderNormSq θ := by linarith
  have hpos := positive_projection_of_order_bound G h q hq hmiss hr
  exact synchronous_of_positive_projection G hG θ (cosOrder θ) (sinOrder θ)
    hpos (fun i => (localMinimum_vertex_conditions G h i).1)

/-- The irrational threshold from the elementary missing-neighbor argument.
The threshold is inclusive because the graph normalization is delta/(n-1),
which supplies a strict finite-size improvement over the limiting inequality. -/
theorem localMinimum_synchronous_sqrt_two {n : ℕ} (hn : 2 ≤ n) (G : Graph n)
    (hG : (3 - Real.sqrt 2)/2 ≤ connectivity G) {θ : Phase n}
    (h : IsLocalMinimum G θ) : Synchronous θ := by
  classical
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hslo : 1 < Real.sqrt 2 := by nlinarith
  have hshi : Real.sqrt 2 < 2 := by nlinarith
  let a : ℝ := (Real.sqrt 2 - 1)/2
  have ha : 0 < a := by dsimp [a]; linarith
  have hal : a < 1/2 := by dsimp [a]; linarith
  have hae : 2*a^2 + 2*a = 1/2 := by dsimp [a]; nlinarith
  have ht : (3 - Real.sqrt 2)/2 = 1-a := by dsimp [a]; ring
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hden : (0 : ℝ) < ((n-1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < n-1 by omega)
  have hcast : ((n-1 : ℕ) : ℝ) = (n : ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
  have hmin : (1-a)*((n : ℝ)-1) ≤ (minimumDegree G : ℝ) := by
    have hh := (le_div_iff₀ hden).mp hG
    simpa only [connectivity, hcast, ht] using hh
  have hdegree : (n : ℝ) < 2*((minimumDegree G : ℝ)+1) := by
    have hpos : 0 < (1/2-a)*((n : ℝ)-1) :=
      mul_pos (by linarith) (by linarith)
    nlinarith
  have hpre : G.Preconnected := by
    apply preconnected_of_minDegree G
    change n < 2*(minimumDegree G+1)
    exact_mod_cast hdegree
  let q : ℝ := a*((n : ℝ)-1)
  have hq : 0 ≤ q := by
    dsimp [q]
    exact mul_nonneg ha.le (by linarith)
  have hmiss : ∀ i, missingCount G i ≤ q := by
    intro i
    have hm : minimumDegree G ≤ G.degree i := G.minDegree_le_degree i
    have hmR : (minimumDegree G : ℝ) ≤ (G.degree i : ℝ) := by exact_mod_cast hm
    have he := degree_add_missingCount G i
    dsimp [q]
    nlinarith
  have hlt : q < a*(n : ℝ) := by dsimp [q]; nlinarith
  have han : 0 < a*(n : ℝ) := mul_pos ha hn0
  have hprod : 0 < (a*(n : ℝ)-q)*(a*(n : ℝ)+q) :=
    mul_pos (by linarith) (by linarith)
  have hsq : q^2 < (a*(n : ℝ))^2 := by nlinarith
  have hlin : 2*(n : ℝ)*q < 2*(n : ℝ)*(a*(n : ℝ)) :=
    mul_lt_mul_of_pos_left hlt (by positivity)
  have he : 2*(a*(n : ℝ))^2 + 2*(n : ℝ)*(a*(n : ℝ)) = (n : ℝ)^2/2 := by
    calc
      _ = (2*a^2+2*a)*(n : ℝ)^2 := by ring
      _ = _ := by rw [hae]; ring
  apply synchronous_of_missingCount_bound G hpre h q hq hmiss
  linarith

theorem universalSynchronization_sqrt_two :
    UniversalSynchronization ((3 - Real.sqrt 2)/2) := by
  intro n hn G hG θ hθ
  exact localMinimum_synchronous_sqrt_two hn G hG hθ

#print axioms synchronous_of_missingCount_bound
#print axioms localMinimum_synchronous_sqrt_two
#print axioms universalSynchronization_sqrt_two

end KuramotoCore
