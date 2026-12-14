import LiftedDynamics
import Attraction

/-!
A lower witness needs a strictly positive pinned Hessian, not just a local
minimum. This is the version supplied by the seven-cluster construction.
-/
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace
namespace Dynamics.Quarter

variable {n : ℕ} {G : Graph n} {θ : Phase n}

def GroundedGap (G : Graph n) (θ : Phase n) : Prop :=
  ∃ (i : Fin n) (c : ℝ), 0 < c ∧
    ∀ v : Phase n, v i = 0 → c * (∑ j, (v j)^2) ≤ second G θ v

theorem grounded_horizontal (hg : GroundedGap G θ) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : H n, c * ‖v‖^2 ≤ second G θ (L n v) := by
  obtain ⟨i,c,hc,hg⟩ := hg
  refine ⟨c,hc,?_⟩
  intro v
  let a := L n v i
  let w : Phase n := fun j => L n v j - a
  have hq : second G θ w = second G θ (L n v) := by
    have h (p : Pair n) : d w p = d (L n v) p := sub_sub_sub_cancel_right _ _ _
    simp only [second,h]
  have he : (∑ j, (w j)^2) = ‖v‖^2 + (n:ℝ)*a^2 := by
    have h (j : Fin n) : w j ^ 2 = L n v j * L n v j - 2*a*L n v j + a^2 := by
      unfold w
      ring
    simp_rw [h]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,sum_L,
      ← inner_eq_sum_L,real_inner_self_eq_norm_sq,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_zero,sub_zero]
  rw [← hq]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) (hg w (sub_self _))
  rw [he]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

theorem realizes_about_phase (hn : 0 < n) {f : ChartFlow (H n)}
    (hf : f.F = torqueField G 0) (θ : Phase n) :
    Realizes (f.atPoint (centreMap hn θ)) G θ (L n) := by
  apply realizes_of_torque
  intro x i
  rw [ChartFlow.atPoint_F,hf,L_torqueField,zero_add,map_add,L_centreMap]
  have h : centre θ + L n x = θ + L n x + fun _ => -((∑ j, θ j) / (n:ℝ)) := by
    funext j
    simp only [centre,Pi.add_apply]
    ring
  rw [h,torque_add_common]

/-- The grounded condition alone gives an open set in full phase space
with a nonsynchronous limiting phase configuration. -/
theorem open_nonsync_basin (hn : 0 < n) {f : ChartFlow (H n)}
    (hf : f.F = torqueField G 0) (hz : Stationary G θ)
    (hg : GroundedGap G θ) (hns : ¬Sync θ) :
    ∃ A : Set (Phase n), IsOpen A ∧ θ ∈ A ∧
      ∀ y ∈ A, ∃ p : Phase n, Tendsto (liftFlow hn f y) atTop (𝓝 p) ∧ ¬Sync p := by
  let p := centreMap hn θ
  have q : Realizes (f.atPoint p) G θ (L n) := realizes_about_phase hn hf θ
  obtain ⟨c,hc,hc'⟩ := grounded_horizontal hg
  have ha (v : H n) : ⟪v,(f.atPoint p).J 0 v⟫_ℝ ≤ -c * ‖v‖^2 := by
    rw [q.second_eq,map_zero,add_zero,neg_mul]
    exact neg_le_neg (hc' v)
  obtain ⟨r,hr,hb⟩ := (f.atPoint p).attraction (q.stationary hz) hc ha
  let a : Phase n → H n := fun y => centreMap hn y - p
  have hcont : Continuous a := (centreMap hn).continuous_of_finiteDimensional.sub continuous_const
  refine ⟨a ⁻¹' Metric.ball 0 r, Metric.isOpen_ball.preimage hcont, ?_, ?_⟩
  · change centreMap hn θ - centreMap hn θ ∈ Metric.ball (0:H n) r
    rw [sub_self]
    exact Metric.mem_ball_self hr
  intro y hy
  have hl := hb (a y) hy
  have h : Tendsto (fun t => f.φ t (centreMap hn y)) atTop (𝓝 p) := by
    have h' := hl.add (tendsto_const_nhds (x := p))
    simpa only [ChartFlow.atPoint_φ, a, add_sub_cancel, add_sub_cancel_left,
      add_sub_cancel_right, sub_add_cancel, zero_add] using h'
  let b := fun _ : Fin n => (∑ i, y i) / (n:ℝ)
  refine ⟨L n p + b, (((L n).continuous_of_finiteDimensional.tendsto p).comp h).add
    (tendsto_const_nhds (x := b)), ?_⟩
  intro hsync
  apply hns
  intro i j
  have h₁ := hsync i j
  simpa only [p,L_centreMap,Pi.add_apply,b,add_sub_add_right_eq_sub,
    centre,sub_sub_sub_cancel_right] using h₁

theorem positive_nonsync_basin (hn : 0 < n) (ν : Measure (Phase n)) [ν.IsAddHaarMeasure]
    {f : ChartFlow (H n)} (hf : f.F = torqueField G 0)
    (hz : Stationary G θ) (hg : GroundedGap G θ) (hns : ¬Sync θ) :
    0 < ν {y | ∃ p : Phase n, Tendsto (liftFlow hn f y) atTop (𝓝 p) ∧ ¬Sync p} := by
  obtain ⟨A,ho,hθ,h⟩ := open_nonsync_basin hn hf hz hg hns
  exact (ho.measure_pos ν ⟨θ,hθ⟩).trans_le (measure_mono h)

#print axioms grounded_horizontal
#print axioms positive_nonsync_basin
end Dynamics.Quarter
