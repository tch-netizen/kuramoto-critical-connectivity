import ThreeQuarterSynchronization

namespace KuramotoCore

/-- Scalar low-moment elimination with an explicit distance below three quarters. -/
theorem nearQuarter_scalar_concentration (N M Y B η : ℝ) (hN : 0 < N)
    (hM : 0 ≤ M) (_hY : 0 ≤ Y) (hB : 0 ≤ B)
    (hsmall : M ≤ (81/1024 : ℝ)*N^2)
    (hlinear : N^2-2*M+Y^2 ≤ 4*B)
    (hquadratic : B^2 ≤ N^4*(1/4+η)^2 - N*M*(N-Y)/2) :
    2*M+Y^2 ≤ (8*η+16*η^2)*N^2 := by
  have hleft : 0 ≤ N^2-2*M+Y^2 := by nlinarith [sq_nonneg N, sq_nonneg Y]
  have hprod : 0 ≤ (4*B-(N^2-2*M+Y^2))*(4*B+(N^2-2*M+Y^2)) := by
    apply mul_nonneg <;> linarith
  have hsquare : (N^2-2*M+Y^2)^2 ≤ 16*B^2 := by nlinarith
  have hcomp := mul_nonneg hM (sq_nonneg (Y-N/2))
  have hquartic : 2*N^2*M+(2*N^2-12*M)*Y^2+4*M^2+Y^4 ≤
      (8*η+16*η^2)*N^4 := by nlinarith
  have hcoef : 0 ≤ N^2-12*M := by nlinarith [sq_nonneg N]
  have hdrop := mul_nonneg hcoef (sq_nonneg Y)
  have hscaled : N^2*(2*M+Y^2) ≤ (8*η+16*η^2)*N^4 := by
    nlinarith [sq_nonneg M, sq_nonneg (Y^2)]
  have he : (8*η+16*η^2)*N^4 = N^2*((8*η+16*η^2)*N^2) := by ring
  rw [he] at hscaled
  exact (mul_le_mul_left (sq_pos_of_pos hN)).mp hscaled

/-- Any nonsynchronous physical local minimum just below three quarters has
small first and second Fourier moments, with an explicit quantitative bound. -/
theorem localMinimum_nearQuarter_concentration {n : ℕ} (hn : 2 ≤ n)
    (G : Graph n) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1/32)
    (hG : (3/4 : ℝ)-η ≤ connectivity G) {θ : Phase n}
    (h : IsLocalMinimum G θ) (hns : ¬ Synchronous θ) :
    2*orderNormSq θ + orderNormSq (fun i => 2*θ i) ≤
      (8*η+16*η^2)*(n : ℝ)^2 := by
  classical
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hden : (0 : ℝ) < ((n-1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < n-1 by omega)
  have hcast : ((n-1 : ℕ) : ℝ) = (n : ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
  have hmin : ((3/4 : ℝ)-η)*((n : ℝ)-1) ≤ (minimumDegree G : ℝ) := by
    have hh := (le_div_iff₀ hden).mp hG
    simpa only [connectivity, hcast] using hh
  have hlower : (23/32 : ℝ)*((n : ℝ)-1) ≤ (minimumDegree G : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith : (23/32 : ℝ) ≤ 3/4-η)
      (by linarith)) hmin
  have hpre : G.Preconnected := by
    apply preconnected_of_minDegree G
    have hd : (n : ℝ) < 2*((minimumDegree G : ℝ)+1) := by linarith
    change n < 2*(minimumDegree G+1)
    exact_mod_cast hd
  let q : ℝ := (1/4+η)*(n : ℝ)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hmiss : ∀ i, missingCount G i ≤ q := by
    intro i
    have hm : minimumDegree G ≤ G.degree i := G.minDegree_le_degree i
    have hmR : (minimumDegree G : ℝ) ≤ (G.degree i : ℝ) := by exact_mod_cast hm
    have he := degree_add_missingCount G i
    dsimp [q]
    nlinarith
  have hsmall0 : orderNormSq θ ≤ q^2 := by
    by_contra hh
    have hp := positive_projection_of_disk_bound G h q hq hmiss (lt_of_not_ge hh)
    exact hns (synchronous_of_positive_projection G hpre θ (cosOrder θ) (sinOrder θ)
      hp (fun i => (localMinimum_vertex_conditions G h i).1))
  have hqmax : q ≤ (9/32 : ℝ)*(n : ℝ) := by
    dsimp [q]
    exact mul_le_mul_of_nonneg_right (by linarith) hn0.le
  have hqprod : 0 ≤ ((9/32 : ℝ)*(n : ℝ)-q)*((9/32 : ℝ)*(n : ℝ)+q) :=
    mul_nonneg (by linarith) (by positivity)
  have hsmall : orderNormSq θ ≤ (81/1024 : ℝ)*(n : ℝ)^2 := by nlinarith
  let B : ℝ := ∑ i : Fin n, missingAbsCos G θ i
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ => missingAbsCos_nonneg G θ i)
  have hlo := missingProjective_lower G θ
  have hup := localMinimum_missingProjective_upper G h
  have hy := secondNorm_sq θ
  have hlinear : (n : ℝ)^2-2*orderNormSq θ+secondNorm θ ^2 ≤ 4*B := by
    dsimp [B]
    nlinarith
  have hrows := localMinimum_global_row_bound G h q hq hmiss
  have htrans := mul_le_mul_of_nonneg_left (transverse_square_sum_lower θ)
    (show (0 : ℝ) ≤ n from Nat.cast_nonneg n)
  have hquadratic : B^2 ≤ (n : ℝ)^4*(1/4+η)^2 -
      (n : ℝ)*orderNormSq θ*((n : ℝ)-secondNorm θ)/2 := by
    dsimp [B, q] at *
    nlinarith
  have hh := nearQuarter_scalar_concentration (n : ℝ) (orderNormSq θ)
    (secondNorm θ) B η hn0 (orderNormSq_nonneg θ) (secondNorm_nonneg θ) hB
    hsmall hlinear hquadratic
  simpa only [secondNorm_sq] using hh

theorem localMinimum_nearQuarter_concentration_nine {n : ℕ} (hn : 2 ≤ n)
    (G : Graph n) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1/32)
    (hG : (3/4 : ℝ)-η ≤ connectivity G) {θ : Phase n}
    (h : IsLocalMinimum G θ) (hns : ¬ Synchronous θ) :
    2*orderNormSq θ + orderNormSq (fun i => 2*θ i) ≤ 9*η*(n : ℝ)^2 := by
  have hh := localMinimum_nearQuarter_concentration hn G η hη0 hη1 hG h hns
  have hp := mul_nonneg hη0 (sub_nonneg.mpr hη1)
  have he : 8*η+16*η^2 ≤ 9*η := by nlinarith
  exact hh.trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))

#print axioms localMinimum_nearQuarter_concentration
#print axioms localMinimum_nearQuarter_concentration_nine

end KuramotoCore
