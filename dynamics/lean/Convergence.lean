import ConvergenceLength
import CitedTheorems

/-!
# Convergence from compact representatives

The trajectory itself need not be bounded a priori. Compactness is used
only for a representative of each energy and gradient-norm pair. The
gradient inequality is used only on the limiting level. An elementary
estimate on every sufficiently late time interval proves that the
trajectory is Cauchy in the original Euclidean space.
-/

namespace Dynamics
open Set Filter Topology

private theorem energy_limit {f : ℝ → ℝ} (h : AntitoneOn f (Ici 0))
    (hb : BddBelow (f '' Ici 0)) :
    ∃ l : ℝ, (∀ t, 0 ≤ t → l ≤ f t) ∧ Tendsto f atTop (𝓝 l) := by
  let l := sInf (f '' Ici 0)
  have hl (t : ℝ) (ht : 0 ≤ t) : l ≤ f t := csInf_le hb ⟨t,ht,rfl⟩
  refine ⟨l,hl,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨_,⟨s,hs,rfl⟩,hsmall⟩ := exists_lt_of_csInf_lt
    ((show (Ici (0 : ℝ)).Nonempty from nonempty_Ici).image f) (show l < l + ε by linarith)
  filter_upwards [eventually_ge_atTop s] with t ht
  have ht0 := le_trans (show 0 ≤ s from hs) ht
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hl t ht0))]
  linarith [h hs ht0 ht]

/-- A real analytic gradient trajectory converges whenever the energy and
the norm of the gradient have simultaneous representatives in a compact set. -/
theorem gradient_converges {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hL : Cited.Lojasiewicz)
    (V : E → ℝ) (g : E → E) (X : ℝ → E) (hV : AnalyticOnNhd ℝ V Set.univ)
    (hg : ∀ x, HasGradientAt V (g x) x) (hgc : Continuous g)
    (hX : ∀ t : ℝ, 0 ≤ t → HasDerivAt X (-g (X t)) t)
    (hk : ∃ K : Set E, IsCompact K ∧ ∀ t : ℝ, 0 ≤ t →
      ∃ y ∈ K, V y = V (X t) ∧ ‖g y‖ = ‖g (X t)‖) :
    ∃ p : E, Tendsto X atTop (𝓝 p) := by
  obtain ⟨K,hK,hrep⟩ := hk
  have hVc : Continuous V := continuous_iff_continuousAt.mpr
    fun x => (hg x).hasFDerivAt.continuousAt
  let v := fun t => -g (X t)
  have hf (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (V ∘ X) (-‖v t‖^2) t := by
    simpa only [v, norm_neg, InnerProductSpace.toDual_apply, inner_neg_right,
      real_inner_self_eq_norm_sq] using (hg (X t)).hasFDerivAt.comp_hasDerivAt t (hX t ht)
  have ha : AntitoneOn (V ∘ X) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun t ht => (hf t ht).continuousAt.continuousWithinAt
    · exact fun t ht =>
        (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · exact fun t ht =>
        (hf t (interior_subset ht)).deriv.trans_le (neg_nonpos.mpr (sq_nonneg _))
  have hbound : BddBelow ((V ∘ X) '' Ici 0) := by
    apply (hK.image hVc).bddBelow.mono
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨y,hy,he,_⟩ := hrep t ht
    exact ⟨y,hy,he⟩
  obtain ⟨l,hl,hlim⟩ := energy_limit ha hbound
  let W := fun t => (V ∘ X) t - l
  have hw (t : ℝ) (ht : 0 ≤ t) : HasDerivAt W (-‖v t‖^2) t := (hf t ht).sub_const l
  have hw0 (t : ℝ) (ht : 0 ≤ t) : 0 ≤ W t := sub_nonneg.mpr (hl t ht)
  have hwa : AntitoneOn W (Ici 0) := fun _ hs _ ht hst => sub_le_sub_right (ha hs ht hst) l
  have hwl : Tendsto W atTop (𝓝 0) := by simpa only [sub_self] using hlim.sub_const l
  obtain ⟨y₀,hy₀,_⟩ := hrep 0 le_rfl
  obtain ⟨b,hb,_,hbK⟩ := Convergence.compact_bound hVc hgc hK ⟨y₀,hy₀⟩ l
    (fun p _ => hL V g hV hg p)
  have hlen : Tendsto (fun t => W t ^ b / b^2) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hb.ne',zero_div] using
      (hwl.rpow_const (p := b) (Or.inr hb.le)).div_const (b^2)
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε hε
  obtain ⟨T,hT⟩ := eventually_atTop.1 (((eventually_ge_atTop (0 : ℝ)).and
    (hwl.eventually (gt_mem_nhds hb))).and (hlen.eventually (gt_mem_nhds hε)))
  have hpair (s u : ℝ) (hs : T ≤ s) (hu : s ≤ u) : dist (X u) (X s) < ε := by
    have hgrad (t : ℝ) (ht : s ≤ t) (hp : 0 < W t) : b * W t ^ (1-b) ≤ ‖v t‖ := by
      obtain ⟨⟨ht0,htb⟩,_⟩ := hT t (hs.trans ht)
      obtain ⟨y,hy,he,hn⟩ := hrep t ht0
      have h := hbK y hy
      rw [he,hn] at h
      dsimp only [v]
      rw [norm_neg]
      exact h hp htb
    refine lt_of_le_of_lt (Convergence.tail_bound hb (hT s hs).1.1 hu hX hw hw0 hwa hgrad) ?_
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (sub_le_self _ (Real.rpow_nonneg (hw0 u ((hT s hs).1.1.trans hu)) _))
      (sq_nonneg b)) (hT s hs).2
  refine ⟨X '' Ici T,image_mem_map (Ici_mem_atTop _),?_⟩
  rintro _ ⟨s,hs,rfl⟩ _ ⟨u,hu,rfl⟩
  rcases le_total s u with h | h
  · exact (dist_comm _ _).trans_lt (hpair s u hs h)
  · exact hpair u s hu h

end Dynamics

#print axioms Dynamics.gradient_converges
