import WeakQuarterCentering

open scoped BigOperators

namespace KuramotoCore.Round12.WeakStray

open TinyTrial

/-- The global weak-concentration decomposition with an exactly centered main
profile. A factor16 of tolerance pays for recentering; the far-angle and torque
bounds refer to the same new origin. -/
theorem exists_centered_weak_quarter_setup {n : ℕ} (hn : 0<n) (θ : Phase n)
    (ρ η : ℝ) (hρ : 0<ρ) (hρ1 : ρ≤1) (hη : 0<η) (hη1 : η≤1)
    (hdef : (n : ℝ)-Real.sqrt (orderNormSq (fun i=>4*θ i))≤
      (cutoffTolerance ρ (η/16))^2*(n : ℝ)/2) :
    ∃ α : ℝ,∃ B : Finset (Fin n),∃ j : Fin n→Fin 4,∃ m : Fin n→ℤ,∃ u : Phase n,
      0<B.card ∧
      (∀ i,θ i=α+QuarterSupport.angle (j i)+u i+(2*Real.pi)*(m i : ℝ)) ∧
      (∑ i∈B,u i)=0 ∧
      (∀ i∈B,|u i|≤2*ρ) ∧
      variance B u≤(cutoffTolerance ρ (η/16)/2)^2*(n : ℝ) ∧
      (∑ i∈B,|u i|)≤cutoffTolerance ρ (η/16)*(n : ℝ) ∧
      ((outside B).card : ℝ)≤cutoffTolerance ρ (η/16)*(n : ℝ)/4 ∧
      ((∑ i∈B,|u i|)+((outside B).card : ℝ))/(n : ℝ)≤η*(ρ^2/8)^3/10000000 ∧
      (∀ e∈outside B,ρ^2/8≤Real.cos (θ e-α)^2 ∧ ρ^2/8≤Real.sin (θ e-α)^2) := by
  have hη16 : 0<η/16 := by positivity
  have hη16one : η/16≤1 := by linarith only [hη1]
  obtain ⟨α,j,m,u,_hu,hθ,hS,hmain,hU,hb,_hsmall,hfar⟩ :=
    exists_weak_quarter_decomposition hn θ ρ (η/16) hρ hρ1 hη16 hη16one hdef
  let B := mainCutoff u ρ
  let T := cutoffTolerance ρ (η/16)
  have htol := cutoffTolerance_bounds ρ (η/16) hρ hρ1 hη16 hη16one
  have hbig := (cutoffTolerance_bounds ρ η hρ hρ1 hη hη1).2
  have hTsmall : T≤ρ^2/16 := by
    have hid : T=cutoffTolerance ρ η/16 := by dsimp [T,cutoffTolerance];ring
    rw [hid]
    exact div_le_div_of_nonneg_right hbig (by norm_num)
  have hρsq : ρ^2≤1 := by nlinarith only [hρ,hρ1]
  have hT1 : T≤1 := by nlinarith only [hTsmall,hρsq]
  have hc := centered_main_bounds hn B u T htol.1.le hT1 hU hb
  have hg := recentered_cutoff_geometry θ α B j m u hθ ρ T hρ hρ1 hTsmall hc.2.1 hmain hfar
  have htorque : ((∑ i∈B,|u i-center B u|)+((outside B).card : ℝ))/(n : ℝ)≤
      η*(ρ^2/8)^3/10000000 := by
    have hnR : (0 : ℝ)<n := by exact_mod_cast hn
    have hTN : 0≤T*(n : ℝ) := mul_nonneg htol.1.le hnR.le
    have hid : η*(ρ^2/8)^3/10000000=2*T := by dsimp [T,cutoffTolerance];ring
    rw [hid]
    apply (div_le_iff₀ hnR).2
    change ((outside B).card : ℝ)≤T*(n : ℝ)/4 at hb
    nlinarith only [hc.2.2.1,hb,hTN]
  exact ⟨α+center B u,B,j,m,(fun i=>u i-center B u),hc.1,hg.1,hc.2.2.2.1,hg.2.1,
    hc.2.2.2.2.trans hS,hc.2.2.1,hb,htorque,hg.2.2⟩

end KuramotoCore.Round12.WeakStray

#print axioms KuramotoCore.Round12.WeakStray.exists_centered_weak_quarter_setup
