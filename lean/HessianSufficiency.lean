import HessianSufficiencyBounds

open scoped BigOperators Topology
open Set Filter

namespace KuramotoCore.HessianSufficiency

theorem edge_sum_eq_half {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    (f : Fin n → Fin n → ℝ) (hsymm : ∀ i j, f i j = f j i) :
    (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ G.Adj i j then f i j else 0) =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then f i j else 0 := by
  classical
  let u := fun i j : Fin n => if i < j ∧ G.Adj i j then f i j else 0
  have hterm (i j : Fin n) : (if G.Adj i j then f i j else 0) = u i j + u j i := by
    by_cases ha : G.Adj i j
    · rcases lt_or_gt_of_ne (G.ne_of_adj ha) with hij | hji
      · simp [u, ha, hij, not_lt_of_ge hij.le]
      · simp [u, ha, G.adj_symm ha, hji, not_lt_of_ge hji.le, hsymm i j]
    · have hb : ¬ G.Adj j i := by simpa only [G.adj_comm] using ha
      simp [u, ha, hb]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j : Fin n => u j i)]
  change (∑ i, ∑ j, u i j) = (1 / 2 : ℝ) * ((∑ i, ∑ j, u i j) + (∑ i, ∑ j, u i j))
  ring

theorem linearForm_eq_stationarity {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    (θ v : Phase n) :
    linearForm G θ v = ∑ i : Fin n, v i *
      (∑ j : Fin n, if G.Adj i j then Real.sin (θ i - θ j) else 0) := by
  classical
  have hsin (i j : Fin n) : Real.sin (θ j - θ i) = -Real.sin (θ i - θ j) := by
    rw [show θ j - θ i = -(θ i - θ j) by ring, Real.sin_neg]
  have hsymm (i j : Fin n) :
      Real.sin (θ i - θ j) * (v i - v j) = Real.sin (θ j - θ i) * (v j - v i) := by
    rw [hsin]
    ring
  have he : linearForm G θ v = (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
      if G.Adj i j then Real.sin (θ i - θ j) * (v i - v j) else 0 := by
    unfold linearForm
    convert edge_sum_eq_half G (fun i j => Real.sin (θ i - θ j) * (v i - v j)) hsymm using 1
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hij : i < j ∧ G.Adj i j <;> simp [hij]
  let P := fun i j : Fin n => if G.Adj i j then Real.sin (θ i - θ j) * v i else 0
  have hterm (i j : Fin n) :
      (if G.Adj i j then Real.sin (θ i - θ j) * (v i - v j) else 0) = P i j + P j i := by
    by_cases ha : G.Adj i j
    · simp [P, ha, G.adj_symm ha, hsin i j]
      ring
    · have hb : ¬ G.Adj j i := by simpa only [G.adj_comm] using ha
      simp [P, ha, hb]
  have hP : (∑ i : Fin n, ∑ j : Fin n, P i j) =
      ∑ i : Fin n, v i * (∑ j : Fin n, if G.Adj i j then Real.sin (θ i - θ j) else 0) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    unfold P
    split_ifs <;> ring
  rw [he]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j : Fin n => P j i), hP]
  ring

theorem linearForm_eq_zero {n : ℕ} (G : Graph n) [DecidableRel G.Adj] (θ v : Phase n)
    (hstat : ∀ i : Fin n,
      (∑ j : Fin n, if G.Adj i j then Real.sin (θ i - θ j) else 0) = 0) :
    linearForm G θ v = 0 := by
  rw [linearForm_eq_stationarity]
  simp [hstat]

theorem energy_grounded {n : ℕ} (G : Graph n) (θ φ : Phase n) (i0 : Fin n) :
    energy G (fun i => θ i + ((φ i - θ i) - (φ i0 - θ i0))) = energy G φ := by
  classical
  unfold energy
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have he : (θ i + ((φ i - θ i) - (φ i0 - θ i0))) -
      (θ j + ((φ j - θ j) - (φ i0 - θ i0))) = φ i - φ j := by ring
  rw [he]

/-- A strict physical Hessian gap after fixing one phase implies an actual local minimum.
The anchor eliminates only the common-rotation direction. A semidefinite hypothesis
without a positive gap is not asserted to suffice. -/
theorem localMinimum_of_grounded_hessian_gap {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    (θ : Phase n) (i0 : Fin n) (κ : ℝ) (hκ : 0 < κ)
    (hstat : ∀ i : Fin n,
      (∑ j : Fin n, if G.Adj i j then Real.sin (θ i - θ j) else 0) = 0)
    (hgap : ∀ v : Phase n, v i0 = 0 →
      κ * (∑ i : Fin n, (v i)^2) ≤ hessianForm G θ v) :
    IsLocalMinimum G θ := by
  let ε : ℝ := κ / (32 * ((n : ℝ)^2 + 1))
  have hden : 0 < 32 * ((n : ℝ)^2 + 1) := by positivity
  have hε : 0 < ε := div_pos hκ hden
  have hεeq : 32 * ε * ((n : ℝ)^2 + 1) = κ := by
    dsimp [ε]
    field_simp
    ring
  have hr : 0 < min 1 ε := lt_min (by norm_num) hε
  have hnear : ∀ᶠ φ in 𝓝 θ, ∀ i j : Fin n,
      |(φ i - φ j) - (θ i - θ j)| < min 1 ε := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    have hc : Continuous (fun φ : Phase n => |(φ i - φ j) - (θ i - θ j)|) := by fun_prop
    have hm : |(θ i - θ j) - (θ i - θ j)| < min 1 ε := by simpa using hr
    exact hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds hm)
  change ∀ᶠ φ in 𝓝 θ, energy G θ ≤ energy G φ
  filter_upwards [hnear] with φ hφ
  let v : Phase n := fun i => (φ i - θ i) - (φ i0 - θ i0)
  have hv0 : v i0 = 0 := by simp [v]
  have hvdiff (i j : Fin n) : v i - v j = (φ i - φ j) - (θ i - θ j) := by
    dsimp [v]
    ring
  have hvε (i j : Fin n) : |v i - v j| ≤ ε := by
    rw [hvdiff]
    exact (hφ i j).le.trans (min_le_right _ _)
  have hv1 (i j : Fin n) : |v i - v j| ≤ 1 := by
    rw [hvdiff]
    exact (hφ i j).le.trans (min_le_left _ _)
  have ht := energy_taylor_lower G θ v ε hvε hv1
  have hl := linearForm_eq_zero G θ v hstat
  have he : energy G (fun i => θ i + v i) = energy G φ := energy_grounded G θ φ i0
  rw [hl, he] at ht
  have hg := hgap v hv0
  have hs : 0 ≤ ∑ i : Fin n, (v i)^2 := Finset.sum_nonneg (fun i hi => sq_nonneg _)
  have hsq := edgeSquares_le G v
  have herr := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2 * ε by positivity)
  have hfactor : 0 ≤ κ / 2 - 8 * ε * (n : ℝ)^2 := by nlinarith
  have hpos := mul_nonneg hfactor hs
  nlinarith

end KuramotoCore.HessianSufficiency
