import S7AnalyticDefs

open scoped BigOperators
open Filter Topology

namespace KuramotoCore.S7Analytic

theorem residual_sum (q w h : ℝ) : ∑ i, residual q w h i=0 := by
  have hs : (∑ i, residual q w h i)= -(∑ i, residual q w h i) := by
    unfold residual
    calc
      _ = ∑ j, ∑ i, preliminary q w h i j*gain q w h i j := Finset.sum_comm
      _ = ∑ j, ∑ i, -(preliminary q w h j i*gain q w h j i) := by
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro i hi
        rw [preliminary_symm q w h i j,gain_skew q w h j i]
        ring
      _ = _ := by simp only [Finset.sum_neg_distrib]
  linarith

theorem weighted_stationarity (q w h : ℝ) (hg : PathNonzero (gain q w h)) (i : Fin 7) :
    ∑ j, density q w h i j*gain q w h i j=0 := by
  obtain ⟨h02,h24,h46,h65,h53,h31⟩ := hg
  have hr := S7PathRepair.repairs_residual (residual q w h) (gain q w h)
    (residual_sum q w h) (gain_skew q w h) h02 h24 h46 h65 h53 h31 i
  simpa [density,add_mul,Finset.sum_add_distrib,residual] using hr

theorem stationarity {q : ℝ} (hq : 0<q) (w h : ℝ)
    (hg : PathNonzero (gain q w h)) (i : Fin 7) :
    ∑ j, density q w h i j*mass q j*Real.sin (phase w h i-phase w h j)=0 := by
  have hstat := weighted_stationarity q w h hg i
  have he : (∑ j, density q w h i j*gain q w h i j)=
      mass q i*∑ j, density q w h i j*mass q j*Real.sin (phase w h i-phase w h j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [phase_sin_sub]
    unfold gain
    ring
  rw [he] at hstat
  exact (mul_eq_zero.mp hstat).resolve_left (mass_pos hq i).ne'

theorem phase_continuous (w : ℝ) (i : Fin 7) : Continuous (fun h => phase w h i) := by
  have ha : Continuous (fun h : ℝ => 2*Real.arctan (h/2)) :=
    continuous_const.mul (Real.continuous_arctan.comp (continuous_id.div_const 2))
  have hb : Continuous (fun h : ℝ => 2*Real.arctan (w*h/2)) :=
    continuous_const.mul (Real.continuous_arctan.comp ((continuous_const.mul continuous_id).div_const 2))
  fin_cases i <;> simp only [phase,Matrix.cons_val_zero,Matrix.cons_val_succ]
  · exact ha.neg
  · exact ha
  · exact continuous_const.sub hb
  · exact continuous_const.add hb
  · exact continuous_const.sub ha
  · exact continuous_const.add ha
  · exact continuous_const

theorem gain_continuous (q w : ℝ) (i j : Fin 7) : Continuous (fun h => gain q w h i j) := by
  have he : (fun h => gain q w h i j)=
      fun h => mass q i*mass q j*Real.sin (phase w h i-phase w h j) := by
    funext h
    rw [phase_sin_sub]
    rfl
  rw [he]
  exact continuous_const.mul (Real.continuous_sin.comp ((phase_continuous w i).sub (phase_continuous w j)))

theorem pathNonzero_zero {q : ℝ} (hq : 0<q) (w : ℝ) : PathNonzero (gain q w 0) := by
  have h0 := (mass_pos hq 0).ne'
  have h1 := (mass_pos hq 1).ne'
  have h2 := (mass_pos hq 2).ne'
  have h3 := (mass_pos hq 3).ne'
  have h4 := (mass_pos hq 4).ne'
  have h5 := (mass_pos hq 5).ne'
  have h6 := (mass_pos hq 6).ne'
  simp [PathNonzero,gain,sine,directionCos,directionSin,S7Physical.stereoCos,S7Physical.stereoSin,
    h0,h1,h2,h3,h4,h5,h6]

theorem eventually_pathNonzero {q : ℝ} (hq : 0<q) (w : ℝ) :
    ∀ᶠ h in 𝓝 (0:ℝ), PathNonzero (gain q w h) := by
  obtain ⟨h02,h24,h46,h65,h53,h31⟩ := pathNonzero_zero hq w
  filter_upwards [(gain_continuous q w 0 2).continuousAt.eventually_ne h02,
    (gain_continuous q w 2 4).continuousAt.eventually_ne h24,
    (gain_continuous q w 4 6).continuousAt.eventually_ne h46,
    (gain_continuous q w 6 5).continuousAt.eventually_ne h65,
    (gain_continuous q w 5 3).continuousAt.eventually_ne h53,
    (gain_continuous q w 3 1).continuousAt.eventually_ne h31]
    with h ha hb hc hd he hf
  exact ⟨ha,hb,hc,hd,he,hf⟩

theorem eventually_stationary {q : ℝ} (hq : 0<q) (w : ℝ) :
    ∀ᶠ h in 𝓝 (0:ℝ), ∀ i : Fin 7,
      (∑ j, density q w h i j*mass q j*Real.sin (phase w h i-phase w h j))=0 := by
  filter_upwards [eventually_pathNonzero hq w] with h hh
  exact stationarity hq w h hh

end KuramotoCore.S7Analytic

#print axioms KuramotoCore.S7Analytic.eventually_stationary
