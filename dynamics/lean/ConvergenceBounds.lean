import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform gradient bounds at a limiting energy

On a compact set of representatives, a single small parameter can be used
for the energy window, the coefficient, and the exponent. There is no
claim of compactness of the original trajectory.
-/

open Set Filter Topology

namespace Dynamics.Convergence

variable {E : Type*} [NormedAddCommGroup E]
  {V : E → ℝ} {g : E → E}

/-- Decreasing the exponent parameter weakens the estimate at gaps below one. -/
private theorem weaken_bound {d a b c m : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (hb : 0 ≤ b) (ha : b ≤ a) (hc : b ≤ c)
    (h : c * d ^ (1-a) ≤ m) : b * d ^ (1-b) ≤ m :=
  le_trans (mul_le_mul hc
    (Real.rpow_le_rpow_of_exponent_ge hd hd' (sub_le_sub_left ha 1))
    (Real.rpow_nonneg hd.le _) (hb.trans hc)) h

/-- A local gradient inequality on the critical level admits a common
positive constant on all of a compact set, for small positive gaps. -/
theorem compact_bound (hV : Continuous V) (hgc : Continuous g)
    {K : Set E} (hk : IsCompact K) (hn : K.Nonempty) (l : ℝ)
    (hloc : ∀ p, V p = l → g p = 0 →
      ∃ a c r : ℝ, 0 < a ∧ a < 1 ∧ 0 < c ∧ 0 < r ∧
        ∀ z, ‖z - p‖ < r → c * |V z - V p| ^ (1 - a) ≤ ‖g z‖) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ y ∈ K,
      0 < V y - l → V y - l < b → b * (V y - l) ^ (1-b) ≤ ‖g y‖ := by
  classical
  have local_bound (x : E) :
      ∃ (U : Set E) (b : ℝ), IsOpen U ∧ x ∈ U ∧ 0 < b ∧ b < 1 ∧
        ∀ y ∈ U, 0 < V y - l → V y - l < b → b * (V y - l) ^ (1-b) ≤ ‖g y‖ := by
    by_cases he : V x = l
    · by_cases hg : g x = 0
      · obtain ⟨a,c,r,ha,ha',hc,hr,h⟩ := hloc x he hg
        have hb := lt_min ha hc
        have hb' := (min_le_left a c).trans_lt ha'
        refine ⟨Metric.ball x r,min a c,Metric.isOpen_ball,Metric.mem_ball_self hr,hb,hb',?_⟩
        intro y hy hd hd'
        have hh := h y (by rwa [← dist_eq_norm])
        rw [he, abs_of_pos hd] at hh
        exact weaken_bound hd (hd'.trans hb').le hb.le (min_le_left _ _) (min_le_right _ _) hh
      · have hx := norm_pos_iff.mpr hg
        let b := min (1/2 : ℝ) (‖g x‖ / 2)
        have hb : 0 < b := lt_min (by norm_num) (half_pos hx)
        have hb' : b < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        refine ⟨{y | b < ‖g y‖},b,isOpen_lt continuous_const hgc.norm,
          lt_of_le_of_lt (min_le_right _ _) (half_lt_self hx),hb,hb',?_⟩
        intro y hy hd hd'
        exact (mul_le_of_le_one_right hb.le (Real.rpow_le_one hd.le
          (hd'.trans hb').le (sub_nonneg.mpr hb'.le))).trans (le_of_lt hy)
    · have hx : 0 < |V x - l| := abs_pos.mpr (sub_ne_zero.mpr he)
      let b := min (1/2 : ℝ) (|V x - l| / 2)
      refine ⟨{y | b < |V y - l|},b,isOpen_lt continuous_const (hV.sub continuous_const).abs,
        lt_of_le_of_lt (min_le_right _ _) (half_lt_self hx),
        lt_min (by norm_num) (half_pos hx),lt_of_le_of_lt (min_le_left _ _) (by norm_num),?_⟩
      intro y hy hd hd'
      change b < |V y - l| at hy
      rw [abs_of_pos hd] at hy
      exact (lt_asymm hd' hy).elim
  choose U b ho hx hb hb' h using local_bound
  obtain ⟨I,hI⟩ := hk.elim_finite_subcover U ho (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  obtain ⟨k,hk'⟩ := hn
  obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp (hI hk')
  obtain ⟨j,_,hj⟩ := I.exists_min_image b ⟨i,hi⟩
  refine ⟨b j,hb j,hb' j,?_⟩
  intro y hy hd hd'
  obtain ⟨s,hs,hsy⟩ := mem_iUnion₂.mp (hI hy)
  exact weaken_bound hd (hd'.trans (hb' j)).le (hb j).le (hj s hs) (hj s hs)
    (h s y hsy hd (hd'.trans_le (hj s hs)))

end Dynamics.Convergence
