import HessianSufficiency

open Filter Topology

namespace KuramotoCore

open HessianSufficiency

/-- The third directional derivative of the physical graph energy. -/
noncomputable def cubicForm {n : ℕ} (G : Graph n) (θ v : Phase n) : ℝ := by
  classical
  exact ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ G.Adj i j then
    -Real.sin (θ i-θ j) * (v i-v j)^3 else 0

private noncomputable def edgeFourth {n : ℕ} (G : Graph n) (v : Phase n) : ℝ := by
  classical
  exact ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ G.Adj i j then (v i-v j)^4 else 0

private theorem abs_pow_four (d : ℝ) : |d|^4 = d^4 := by
  calc
    _ = (|d|^2)^2 := by ring
    _ = (d^2)^2 := by rw [sq_abs]
    _ = _ := by ring

theorem edge_cubic_taylor_bound (a d : ℝ) (hd : |d| ≤ 1) :
    |(1-Real.cos (a+d)) - (1-Real.cos a) - Real.sin a*d -
      (1/2 : ℝ)*Real.cos a*d^2 - (1/6 : ℝ)*(-Real.sin a)*d^3| ≤ d^4 := by
  have hc := Real.cos_bound hd
  have hs := Real.sin_bound hd
  rw [abs_pow_four] at hc hs
  have hca : |Real.cos a| * |Real.cos d-(1-d^2/2)| ≤ d^4*(5/96) := by
    calc
      _ ≤ 1*|Real.cos d-(1-d^2/2)| :=
        mul_le_mul_of_nonneg_right (Real.abs_cos_le_one a) (abs_nonneg _)
      _ ≤ _ := by simpa using hc
  have hsa : |Real.sin a| * |Real.sin d-(d-d^3/6)| ≤ d^4*(5/96) := by
    calc
      _ ≤ 1*|Real.sin d-(d-d^3/6)| :=
        mul_le_mul_of_nonneg_right (Real.abs_sin_le_one a) (abs_nonneg _)
      _ ≤ _ := by simpa using hs
  calc
    _ = |-(Real.cos a*(Real.cos d-(1-d^2/2))) +
        Real.sin a*(Real.sin d-(d-d^3/6))| := by
      congr 1
      rw [Real.cos_add]
      ring
    _ ≤ |Real.cos a| * |Real.cos d-(1-d^2/2)| +
        |Real.sin a| * |Real.sin d-(d-d^3/6)| := by
      have hh := abs_add (-(Real.cos a*(Real.cos d-(1-d^2/2))))
        (Real.sin a*(Real.sin d-(d-d^3/6)))
      simpa only [abs_neg, abs_mul] using hh
    _ ≤ _ := by nlinarith [pow_nonneg (sq_nonneg d) 2]

private theorem energy_cubic_taylor_upper {n : ℕ} (G : Graph n) (θ v : Phase n)
    (hunit : ∀ i j, |v i-v j| ≤ 1) :
    energy G (fun i => θ i+v i) ≤ energy G θ + linearForm G θ v +
      (1/2 : ℝ)*hessianForm G θ v + (1/6 : ℝ)*cubicForm G θ v + edgeFourth G v := by
  classical
  unfold energy linearForm hessianForm cubicForm edgeFourth
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  split_ifs
  · have hh := le_of_abs_le (edge_cubic_taylor_bound (θ i-θ j) (v i-v j) (hunit i j))
    rw [show (θ i+v i)-(θ j+v j) = (θ i-θ j)+(v i-v j) by ring]
    linarith
  · norm_num

theorem cubicForm_smul {n : ℕ} (G : Graph n) (θ v : Phase n) (t : ℝ) :
    cubicForm G θ (fun i => t*v i) = t^3*cubicForm G θ v := by
  classical
  unfold cubicForm
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs <;> ring

private theorem linearForm_smul {n : ℕ} (G : Graph n) (θ v : Phase n) (t : ℝ) :
    linearForm G θ (fun i => t*v i) = t*linearForm G θ v := by
  classical
  unfold linearForm
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs <;> ring

private theorem hessianForm_smul {n : ℕ} (G : Graph n) (θ v : Phase n) (t : ℝ) :
    hessianForm G θ (fun i => t*v i) = t^2*hessianForm G θ v := by
  classical
  unfold hessianForm
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs <;> ring

private theorem edgeFourth_smul {n : ℕ} (G : Graph n) (v : Phase n) (t : ℝ) :
    edgeFourth G (fun i => t*v i) = t^4*edgeFourth G v := by
  classical
  unfold edgeFourth
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs <;> ring

private theorem localMinimum_cubic_nonneg {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (v : Phase n) (hH : hessianForm G θ v = 0) :
    0 ≤ cubicForm G θ v := by
  classical
  have hz : linearShift θ v 0 = θ := by
    funext i
    simp [linearShift]
  have hp : IsLocalMin (energy G) (linearShift θ v 0) := by rw [hz]; exact h
  have hpull := hp.comp_continuous (continuous_linearShift θ v).continuousAt
  have he : ∀ᶠ t : ℝ in 𝓝 0, energy G θ ≤ energy G (fun i => θ i+t*v i) := by
    simpa only [IsLocalMin, IsMinFilter, Function.comp_apply, hz, linearShift] using hpull
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j : Fin n, |t*v i-t*v j| ≤ 1 := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    have hc : Continuous (fun t : ℝ => |t*v i-t*v j|) := by fun_prop
    have hh := hc.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (show |(0 : ℝ)*v i-0*v j| < 1 by norm_num))
    exact Filter.mem_of_superset hh (by
      intro t ht
      change |t*v i-t*v j| ≤ 1
      exact le_of_lt ht)
  have hlin : linearForm G θ v = 0 := linearForm_eq_zero G θ v
    (fun i => (localMinimum_vertex_conditions G h i).1)
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 ≤ (1/6 : ℝ)*cubicForm G θ v + t*edgeFourth G v := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,
      hsmall.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hst hpos
    have hu := energy_cubic_taylor_upper G θ (fun i => t*v i) hst
    rw [linearForm_smul, hlin, hessianForm_smul, hH, cubicForm_smul, edgeFourth_smul] at hu
    have hb : 0 ≤ (1/6 : ℝ)*(t^3*cubicForm G θ v) + t^4*edgeFourth G v := by linarith
    have hf : (1/6 : ℝ)*(t^3*cubicForm G θ v) + t^4*edgeFourth G v =
        t^3*((1/6 : ℝ)*cubicForm G θ v+t*edgeFourth G v) := by ring
    rw [hf] at hb
    exact nonneg_of_mul_nonneg_right hb (pow_pos hpos 3)
  have hc : Continuous (fun t : ℝ => (1/6 : ℝ)*cubicForm G θ v+t*edgeFourth G v) := by
    fun_prop
  have hl : Tendsto (fun t : ℝ => (1/6 : ℝ)*cubicForm G θ v+t*edgeFourth G v)
      (𝓝[>] 0) (𝓝 ((1/6 : ℝ)*cubicForm G θ v)) := by
    simpa using hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hh : 0 ≤ (1/6 : ℝ)*cubicForm G θ v := ge_of_tendsto hl hbound
  linarith

/-- At any physical local minimum, the cubic derivative vanishes in every
null direction of the physical Hessian. No nondegeneracy assumption is made. -/
theorem localMinimum_cubic_eq_zero_of_hessian_zero {n : ℕ} (G : Graph n)
    {θ : Phase n} (h : IsLocalMinimum G θ) (v : Phase n)
    (hH : hessianForm G θ v = 0) : cubicForm G θ v = 0 := by
  have hp := localMinimum_cubic_nonneg G h v hH
  have hmH : hessianForm G θ (fun i => (-1 : ℝ)*v i) = 0 := by
    rw [hessianForm_smul, hH, mul_zero]
  have hm := localMinimum_cubic_nonneg G h (fun i => (-1 : ℝ)*v i) hmH
  rw [cubicForm_smul] at hm
  norm_num at hm
  linarith

#print axioms localMinimum_cubic_eq_zero_of_hessian_zero

end KuramotoCore
