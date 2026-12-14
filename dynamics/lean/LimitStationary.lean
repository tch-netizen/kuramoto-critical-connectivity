import KernelBasin

/-!
# Limit points of convergent forward trajectories are stationary

The scalar projection onto the purported nonzero endpoint velocity
would have an eventually positive lower bound on its derivative. This
is incompatible with the vanishing of its unit-time increments.
-/

open Filter Set Topology
open scoped InnerProductSpace

namespace Dynamics.ChartFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem stationary_of_tendsto (f : ChartFlow E) {x p : E}
    (ht : Tendsto (fun t => f.φ t x) atTop (𝓝 p)) : f.F p = 0 := by
  by_contra h
  let g := fun t : ℝ => ⟪f.φ t x,f.F p⟫_ℝ
  let v := fun t : ℝ => ⟪f.F (f.φ t x),f.F p⟫_ℝ
  have hg (t : ℝ) (ht₀ : 0 ≤ t) : HasDerivAt g (v t) t := by
    simpa only [inner_zero_right, zero_add] using
      (f.ode x t ht₀).inner ℝ (hasDerivAt_const t (f.F p))
  have hg_lim : Tendsto g atTop (𝓝 ⟪p,f.F p⟫_ℝ) := ht.inner tendsto_const_nhds
  have hv_lim : Tendsto v atTop (𝓝 ⟪f.F p,f.F p⟫_ℝ) :=
    (((f.dF p).continuousAt.tendsto).comp ht).inner tendsto_const_nhds
  have hshift : Tendsto (fun t : ℝ => t+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_id
  have hinc : Tendsto (fun t : ℝ => g (t+1) - g t) atTop (𝓝 0) := by
    simpa only [sub_self] using (hg_lim.comp hshift).sub hg_lim
  have hp : 0 < ⟪f.F p,f.F p⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr h)
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((eventually_ge_atTop (0 : ℝ)).and
    ((hinc.eventually (gt_mem_nhds (half_pos hp))).and
      (hv_lim.eventually (lt_mem_nhds (half_lt_self hp)))))
  obtain ⟨hT₀, hsmall, _⟩ := hT T le_rfl
  have hc : ContinuousOn g (Icc T (T+1)) :=
    fun t ht' => (hg t (hT₀.trans ht'.1)).continuousAt.continuousWithinAt
  obtain ⟨t,ht',hs⟩ := exists_hasDerivAt_eq_slope g v (lt_add_one T) hc
    (fun u hu => hg u (hT₀.trans hu.1.le))
  rw [add_sub_cancel_left, div_one] at hs
  exact (lt_asymm hsmall) (hs ▸ (hT t ht'.1.le).2.2)

#print axioms stationary_of_tendsto

end Dynamics.ChartFlow
