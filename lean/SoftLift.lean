import SoftLiftEnergy
import StrictLift

open scoped BigOperators Topology
open Set Filter

namespace KuramotoCore.CliqueBlowup

variable {n m : ℕ}

noncomputable def averagePhase (φ : Phase (n * m)) : Phase n :=
  fiberMean (fun p : Vertex n m => φ (labels p))

noncomputable def deviationPhase (φ : Phase (n * m)) : Phase (n * m) :=
  fun z => φ z - phase (averagePhase φ) z

theorem averagePhase_phase (hm : 0 < m) (θ : Phase n) :
    averagePhase (phase θ (m := m)) = θ := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  funext i
  simp [averagePhase, fiberMean, phase]
  field_simp

theorem deviationPhase_phase (hm : 0 < m) (θ : Phase n) :
    deviationPhase (phase θ (m := m)) = 0 := by
  funext z
  simp [deviationPhase, averagePhase_phase hm]

theorem deviationPhase_sum (hm : 0 < m) (φ : Phase (n * m)) (i : Fin n) :
    (∑ b : Fin m, deviationPhase φ (labels (i, b))) = 0 := by
  simpa only [deviationPhase, phase, Equiv.symm_apply_apply, averagePhase, fiberDeviation] using
    fiberDeviation_sum hm (fun p : Vertex n m => φ (labels p)) i

theorem phase_average_add_deviation (φ : Phase (n * m)) :
    (fun z => phase (averagePhase φ) z + deviationPhase φ z) = φ := by
  funext z
  simp [deviationPhase]

theorem continuous_averagePhase : Continuous (averagePhase (n := n) (m := m)) := by
  apply continuous_pi
  intro i
  unfold averagePhase fiberMean
  fun_prop

theorem continuous_deviationPhase : Continuous (deviationPhase (n := n) (m := m)) := by
  apply continuous_pi
  intro z
  change Continuous (fun φ : Phase (n * m) => φ z - averagePhase φ (labels.symm z).1)
  exact (continuous_apply z).sub ((continuous_apply (labels.symm z).1).comp continuous_averagePhase)

theorem continuous_cosineWeight_row (G : Graph n) (i : Fin n) :
    Continuous (fun θ : Phase n => ∑ j : Fin n, cosineWeight G θ i j) := by
  classical
  apply continuous_finset_sum
  intro j hj
  unfold cosineWeight
  split_ifs <;> fun_prop

noncomputable def transverseRadius (n m : ℕ) : ℝ :=
  (m : ℝ) / (64 * (((n * m : ℕ) : ℝ)^2 + 1))

theorem transverseRadius_pos (hm : 0 < m) : 0 < transverseRadius n m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  unfold transverseRadius
  positivity

/-- Small zero-fiber-mean changes cannot lower energy near a uniform fiber phase
whose base cosine rows are at least -1/2. Base stationarity is not required. -/
theorem transverse_energy_lower (G : Graph n) [DecidableRel G.Adj] (ψ : Phase n)
    (hm : 0 < m) (v : Phase (n * m))
    (hzero : ∀ i : Fin n, (∑ b : Fin m, v (labels (i, b))) = 0)
    (hrow : ∀ i : Fin n, -(1 / 2 : ℝ) ≤ ∑ j : Fin n, cosineWeight G ψ i j)
    (hsmall : ∀ a b : Fin (n * m), |v a - v b| ≤ min 1 (transverseRadius n m)) :
    energy (graph G (m := m)) (phase ψ) ≤ energy (graph G) (fun z => phase ψ z + v z) := by
  let ε := transverseRadius n m
  have hε : 0 < ε := transverseRadius_pos hm
  have hden : (0 : ℝ) < 64 * (((n * m : ℕ) : ℝ)^2 + 1) := by positivity
  have heq : 64 * ε * (((n * m : ℕ) : ℝ)^2 + 1) = (m : ℝ) := by
    dsimp [ε, transverseRadius]
    field_simp
    ring
  have ht := HessianSufficiency.energy_taylor_lower (graph G) (phase ψ) v ε
    (fun a b => (hsmall a b).trans (min_le_right _ _))
    (fun a b => (hsmall a b).trans (min_le_left _ _))
  rw [transverse_linearForm_zero G ψ v hzero] at ht
  have hH := graph_transverse_hessian_lower G ψ hm v hzero hrow
  have hS : 0 ≤ ∑ z : Fin (n * m), (v z)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsq := HessianSufficiency.edgeSquares_le (graph G) v
  have herr := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2 * ε by positivity)
  have hfactor : 0 ≤ (m : ℝ) / 4 - 8 * ε * (((n * m : ℕ) : ℝ)^2) := by
    nlinarith [mul_nonneg hε.le (sq_nonneg ((n * m : ℕ) : ℝ))]
  have hpos := mul_nonneg hfactor hS
  nlinarith

/-- Every ordinary local minimum survives every positive clique blowup,
including local minima whose base Hessian is degenerate. -/
theorem phase_isLocalMinimum (G : Graph n) [DecidableRel G.Adj]
    (θ : Phase n) (hm : 0 < m) (hlocal : IsLocalMinimum G θ) :
    IsLocalMinimum (graph G (m := m)) (phase θ) := by
  have havg : Tendsto (averagePhase (n := n) (m := m)) (𝓝 (phase θ)) (𝓝 θ) := by
    simpa only [averagePhase_phase hm] using continuous_averagePhase.tendsto (phase θ (m := m))
  have hbase : ∀ᶠ φ in 𝓝 (phase θ (m := m)), energy G θ ≤ energy G (averagePhase φ) :=
    havg.eventually hlocal
  have hrowθ (i : Fin n) : 0 ≤ ∑ j : Fin n, cosineWeight G θ i j := by
    rw [cosineWeight_row_eq]
    exact (localMinimum_vertex_conditions G hlocal i).2
  have hrows : ∀ᶠ φ in 𝓝 (phase θ (m := m)),
      ∀ i : Fin n, -(1 / 2 : ℝ) ≤ ∑ j : Fin n, cosineWeight G (averagePhase φ) i j := by
    rw [Filter.eventually_all]
    intro i
    have hc : Continuous (fun φ : Phase (n * m) =>
        ∑ j : Fin n, cosineWeight G (averagePhase φ) i j) :=
      (continuous_cosineWeight_row G i).comp continuous_averagePhase
    have hmemb : -(1 / 2 : ℝ) < ∑ j : Fin n, cosineWeight G (averagePhase (phase θ (m := m))) i j := by
      rw [averagePhase_phase hm]
      linarith [hrowθ i]
    have hn := hc.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hmemb)
    apply Filter.mem_of_superset hn
    intro φ hφ
    change -(1 / 2 : ℝ) < ∑ j : Fin n, cosineWeight G (averagePhase φ) i j at hφ
    change -(1 / 2 : ℝ) ≤ ∑ j : Fin n, cosineWeight G (averagePhase φ) i j
    exact hφ.le
  have hr : 0 < min 1 (transverseRadius n m) := lt_min (by norm_num) (transverseRadius_pos hm)
  have hsmall : ∀ᶠ φ in 𝓝 (phase θ (m := m)), ∀ a b : Fin (n * m),
      |deviationPhase φ a - deviationPhase φ b| < min 1 (transverseRadius n m) := by
    rw [Filter.eventually_all]
    intro a
    rw [Filter.eventually_all]
    intro b
    have hc : Continuous (fun φ : Phase (n * m) => |deviationPhase φ a - deviationPhase φ b|) :=
      ((continuous_apply a).comp continuous_deviationPhase).sub
        ((continuous_apply b).comp continuous_deviationPhase) |>.abs
    have hmemb : |deviationPhase (phase θ (m := m)) a - deviationPhase (phase θ) b| <
        min 1 (transverseRadius n m) := by
      simpa only [deviationPhase_phase hm, Pi.zero_apply, sub_self, abs_zero] using hr
    exact hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds hmemb)
  change ∀ᶠ φ in 𝓝 (phase θ (m := m)), energy (graph G) (phase θ) ≤ energy (graph G) φ
  filter_upwards [hbase, hrows, hsmall] with φ hbaseφ hrowsφ hsmallφ
  have ht := transverse_energy_lower G (averagePhase φ) hm (deviationPhase φ)
    (deviationPhase_sum hm φ) hrowsφ (fun a b => (hsmallφ a b).le)
  rw [phase_average_add_deviation] at ht
  calc
    energy (graph G) (phase θ) ≤ energy (graph G) (phase (averagePhase φ)) := by
      rw [uniform_lift_energy, uniform_lift_energy]
      exact mul_le_mul_of_nonneg_left hbaseφ (sq_nonneg (m : ℝ))
    _ ≤ energy (graph G) φ := ht

end KuramotoCore.CliqueBlowup
