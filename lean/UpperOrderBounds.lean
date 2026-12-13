import NearQuarterConcentration

open scoped BigOperators

namespace KuramotoCore.Round12

/-- The coefficient-retaining low-moment elimination; no near-quarter cutoff
is imposed on the missing-degree fraction. -/
theorem order_scalar_bounds (N M Y B a : ℝ) (hN : 0 < N)
    (hM : 0 ≤ M) (hB : 0 ≤ B) (ha0 : 0 ≤ a) (ha1 : a < 1/2)
    (hsmall : M ≤ a^2*N^2)
    (hlinear : N^2-2*M+Y^2 ≤ 4*B)
    (hquadratic : B^2 ≤ a^2*N^4-N*M*(N-Y)/2) :
    (N^2-2*M+Y^2)^2+8*N*M*(N-Y) ≤ 16*a^2*N^4 ∧
      2*M+(2-12*a^2)*Y^2 ≤ (16*a^2-1)*N^2 := by
  have ha : a^2 ≤ 1/4 := by nlinarith
  have ham := mul_le_mul_of_nonneg_right ha (sq_nonneg N)
  have hleft : 0 ≤ N^2-2*M+Y^2 := by nlinarith [sq_nonneg Y]
  have hprod : 0 ≤ (4*B-(N^2-2*M+Y^2))*(4*B+(N^2-2*M+Y^2)) := by
    apply mul_nonneg <;> linarith
  have hsquare : (N^2-2*M+Y^2)^2 ≤ 16*B^2 := by nlinarith
  have hquartic : (N^2-2*M+Y^2)^2+8*N*M*(N-Y) ≤ 16*a^2*N^4 := by
    nlinarith
  refine ⟨hquartic, ?_⟩
  have hcomp := mul_nonneg hM (sq_nonneg (Y-N/2))
  have hweight := mul_le_mul_of_nonneg_right hsmall (sq_nonneg Y)
  have hscaled : N^2*(2*M+(2-12*a^2)*Y^2) ≤ (16*a^2-1)*N^4 := by
    nlinarith [sq_nonneg M, sq_nonneg (Y^2)]
  rw [show (16*a^2-1)*N^4 = N^2*((16*a^2-1)*N^2) by ring] at hscaled
  exact (mul_le_mul_left (sq_pos_of_pos hN)).mp hscaled

/-- Sharp missing-disc and coefficient-retaining moment necessities for actual
nonsynchronous graph local minima at any closed-degree threshold above one half.
In particular the theorem applies at 0.717, outside Round11's eta <= 1/32 range.
These are necessary conditions, not a synchronization theorem at that density. -/
theorem localMinimum_closed_degree_order_bounds {n : ℕ} (hn : 0 < n)
    (G : Graph n) (u : ℝ) (hu0 : 1/2 < u) (hu1 : u ≤ 1)
    (hdeg : u*(n : ℝ) ≤ (minimumDegree G : ℝ)+1)
    {θ : Phase n} (h : IsLocalMinimum G θ) (hns : ¬ Synchronous θ) :
    orderNormSq θ ≤ (1-u)^2*(n : ℝ)^2 ∧
    ((n : ℝ)^2-2*orderNormSq θ+orderNormSq (fun i => 2*θ i))^2+
      8*(n : ℝ)*orderNormSq θ*((n : ℝ)-secondNorm θ) ≤
        16*(1-u)^2*(n : ℝ)^4 ∧
    2*orderNormSq θ+(2-12*(1-u)^2)*orderNormSq (fun i => 2*θ i) ≤
      (16*(1-u)^2-1)*(n : ℝ)^2 := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpre : G.Preconnected := by
    apply preconnected_of_minDegree G
    have hd : (n : ℝ) < 2*((minimumDegree G : ℝ)+1) := by nlinarith
    change n < 2*(minimumDegree G+1)
    exact_mod_cast hd
  let q : ℝ := (1-u)*(n : ℝ)
  have hq : 0 ≤ q := mul_nonneg (by linarith) hnR.le
  have hmiss : ∀ i, missingCount G i ≤ q := by
    intro i
    have hm : minimumDegree G ≤ G.degree i := G.minDegree_le_degree i
    have hmR : (minimumDegree G : ℝ) ≤ (G.degree i : ℝ) := by exact_mod_cast hm
    have he := degree_add_missingCount G i
    dsimp [q]
    linarith
  have hsmall : orderNormSq θ ≤ q^2 := by
    by_contra hh
    have hp := positive_projection_of_disk_bound G h q hq hmiss (lt_of_not_ge hh)
    exact hns (synchronous_of_positive_projection G hpre θ (cosOrder θ) (sinOrder θ)
      hp (fun i => (localMinimum_vertex_conditions G h i).1))
  have hsmall' : orderNormSq θ ≤ (1-u)^2*(n : ℝ)^2 := by
    simpa only [q, mul_pow] using hsmall
  let B : ℝ := ∑ i : Fin n, missingAbsCos G θ i
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ => missingAbsCos_nonneg G θ i)
  have hlo := missingProjective_lower G θ
  have hup := localMinimum_missingProjective_upper G h
  have hy := secondNorm_sq θ
  have hlinear : (n : ℝ)^2-2*orderNormSq θ+secondNorm θ ^2 ≤ 4*B := by
    dsimp [B]
    nlinarith
  have hrows := localMinimum_global_row_bound G h q hq hmiss
  have htrans := mul_le_mul_of_nonneg_left (transverse_square_sum_lower θ) hnR.le
  have hquadratic : B^2 ≤ (1-u)^2*(n : ℝ)^4 -
      (n : ℝ)*orderNormSq θ*((n : ℝ)-secondNorm θ)/2 := by
    dsimp [B, q] at *
    nlinarith
  have hs := order_scalar_bounds (n : ℝ) (orderNormSq θ) (secondNorm θ) B (1-u)
    hnR (orderNormSq_nonneg θ) hB (by linarith) (by linarith)
    hsmall' hlinear hquadratic
  exact ⟨hsmall', by simpa only [secondNorm_sq] using hs⟩

/-- Explicit order-parameter cap used by the 0.717 relaxation, now derived
for the frozen physical graph model. It asserts no exclusion by itself. -/
theorem localMinimum_second_moment_cap_0717 {n : ℕ} (hn : 0 < n)
    (G : Graph n) (hdeg : (717/1000 : ℝ)*(n : ℝ) ≤ (minimumDegree G : ℝ)+1)
    {θ : Phase n} (h : IsLocalMinimum G θ) (hns : ¬ Synchronous θ) :
    orderNormSq (fun i => 2*θ i) ≤ (521/1000 : ℝ)^2*(n : ℝ)^2 := by
  have hbound := (localMinimum_closed_degree_order_bounds hn G (717/1000)
    (by norm_num) (by norm_num) hdeg h hns).2.2
  have hM := orderNormSq_nonneg θ
  have hN := sq_nonneg (n : ℝ)
  norm_num at hbound ⊢
  nlinarith

end KuramotoCore.Round12

#print axioms KuramotoCore.Round12.order_scalar_bounds
#print axioms KuramotoCore.Round12.localMinimum_closed_degree_order_bounds
#print axioms KuramotoCore.Round12.localMinimum_second_moment_cap_0717
