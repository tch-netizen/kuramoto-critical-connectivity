import EnergyIdentities
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

open Filter Topology

namespace KuramotoCore

/-- A local minimum of a single sinusoid is exactly its global minimum.
This scalar lemma will be applied only through the graph-energy identity below. -/
theorem sinusoid_localMin_iff (c A B : ℝ) :
    IsLocalMin (fun t : ℝ => c + A * (1 - Real.cos t) + B * Real.sin t) 0 ↔
      B = 0 ∧ 0 ≤ A := by
  constructor
  · intro h
    have hd : HasDerivAt
        (fun t : ℝ => c + A * (1 - Real.cos t) + B * Real.sin t) B 0 := by
      convert (hasDerivAt_const (0 : ℝ) c).add
        (((hasDerivAt_const (0 : ℝ) 1).sub (Real.hasDerivAt_cos 0)).const_mul A) |>.add
        ((Real.hasDerivAt_sin 0).const_mul B) using 1
      norm_num
    have hb : B = 0 := h.hasDerivAt_eq_zero hd
    refine ⟨hb, ?_⟩
    have he : ∀ᶠ t : ℝ in 𝓝 0, c ≤ c + A * (1 - Real.cos t) := by
      simpa [IsLocalMin, IsMinFilter, hb] using h
    rcases Metric.eventually_nhds_iff.mp he with ⟨ε, hε, hnear⟩
    let t : ℝ := min (ε / 2) (Real.pi / 2)
    have ht : 0 < t := lt_min (half_pos hε) (half_pos Real.pi_pos)
    have hte : t < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have htp : t < Real.pi :=
      lt_of_le_of_lt (min_le_right _ _) (half_lt_self Real.pi_pos)
    have hc : Real.cos t < 1 := by
      simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ))
        (le_of_lt htp) ht
    have hn := hnear (y := t) (by simpa [Real.dist_eq, abs_of_pos ht] using hte)
    nlinarith
  · rintro ⟨rfl, hA⟩
    change ∀ᶠ t : ℝ in 𝓝 0,
      c + A * (1 - Real.cos 0) + 0 * Real.sin 0 ≤
      c + A * (1 - Real.cos t) + 0 * Real.sin t
    filter_upwards [] with t
    simp only [Real.cos_zero, Real.sin_zero, zero_mul, mul_zero, sub_self, add_zero]
    have hc := Real.cos_le_one t
    nlinarith

noncomputable def shiftCut {n : ℕ} (θ : Phase n) (S : Finset (Fin n))
    (t : ℝ) : Phase n := fun i => θ i + if i ∈ S then t else 0

noncomputable def cutCos {n : ℕ} (G : Graph n) (θ : Phase n)
    (S : Finset (Fin n)) : ℝ := by
  classical
  exact ∑ i : Fin n, ∑ j : Fin n,
    if i ∈ S ∧ j ∉ S ∧ G.Adj i j then Real.cos (θ i - θ j) else 0

noncomputable def cutSin {n : ℕ} (G : Graph n) (θ : Phase n)
    (S : Finset (Fin n)) : ℝ := by
  classical
  exact ∑ i : Fin n, ∑ j : Fin n,
    if i ∈ S ∧ j ∉ S ∧ G.Adj i j then Real.sin (θ i - θ j) else 0

private theorem orderedEnergy_shift_pair {n : ℕ} (G : Graph n) [DecidableRel G.Adj] (θ : Phase n)
    (S : Finset (Fin n)) (t : ℝ) (i j : Fin n) :
    (if G.Adj i j then 1 - Real.cos (shiftCut θ S t i - shiftCut θ S t j) else 0) =
    (if G.Adj i j then 1 - Real.cos (θ i - θ j) else 0) +
    (if i ∈ S ∧ j ∉ S ∧ G.Adj i j then
      Real.cos (θ i - θ j) * (1 - Real.cos t) + Real.sin (θ i - θ j) * Real.sin t else 0) +
    (if j ∈ S ∧ i ∉ S ∧ G.Adj j i then
      Real.cos (θ j - θ i) * (1 - Real.cos t) + Real.sin (θ j - θ i) * Real.sin t else 0) := by
  classical
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> by_cases ha : G.Adj i j
  all_goals have hrev : G.Adj j i ↔ G.Adj i j := G.adj_comm j i
  all_goals simp [shiftCut, hi, hj, ha, hrev, Real.cos_sub, Real.sin_sub,
    Real.cos_add, Real.sin_add]
  all_goals ring

theorem energy_shiftCut {n : ℕ} (G : Graph n) (θ : Phase n)
    (S : Finset (Fin n)) (t : ℝ) :
    energy G (shiftCut θ S t) = energy G θ +
      cutCos G θ S * (1 - Real.cos t) + cutSin G θ S * Real.sin t := by
  classical
  let F : Fin n → Fin n → ℝ := fun i j =>
    if i ∈ S ∧ j ∉ S ∧ G.Adj i j then
      Real.cos (θ i - θ j) * (1 - Real.cos t) + Real.sin (θ i - θ j) * Real.sin t
    else 0
  have heval : (∑ i, ∑ j, F i j) =
      cutCos G θ S * (1 - Real.cos t) + cutSin G θ S * Real.sin t := by
    unfold cutCos cutSin
    simp only [Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [F]
    split_ifs <;> ring
  have hswap : (∑ i, ∑ j, F j i) = ∑ i, ∑ j, F i j := Finset.sum_comm
  have hpair : (∑ i, ∑ j,
      if G.Adj i j then 1 - Real.cos (shiftCut θ S t i - shiftCut θ S t j) else 0) =
      (∑ i, ∑ j, if G.Adj i j then 1 - Real.cos (θ i - θ j) else 0) +
      (∑ i, ∑ j, F i j) + (∑ i, ∑ j, F j i) := by
    simp_rw [orderedEnergy_shift_pair G θ S t]
    simp only [Finset.sum_add_distrib]
    rfl
  rw [energy_eq_half_ordered_sum, energy_eq_half_ordered_sum, hpair, hswap, heval]
  ring

theorem continuous_shiftCut {n : ℕ} (θ : Phase n) (S : Finset (Fin n)) :
    Continuous (shiftCut θ S) := by
  classical
  apply continuous_pi
  intro i
  by_cases hi : i ∈ S
  · simpa [shiftCut, hi] using (continuous_const.add continuous_id :
      Continuous (fun t : ℝ => θ i + t))
  · simpa [shiftCut, hi] using (continuous_const : Continuous (fun _ : ℝ => θ i))

/-- Every local minimum has zero sine current and nonnegative cosine weight
across every cut. No strictness or nondegeneracy assumption is imposed. -/
theorem localMinimum_cut_conditions {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (S : Finset (Fin n)) :
    cutSin G θ S = 0 ∧ 0 ≤ cutCos G θ S := by
  have hp : IsLocalMin (energy G) (shiftCut θ S 0) := by
    have hz : shiftCut θ S 0 = θ := by
      funext i
      simp [shiftCut]
    rw [hz]
    exact h
  have hpath := hp.comp_continuous (continuous_shiftCut θ S).continuousAt
  have hs : IsLocalMin (fun t : ℝ => energy G θ +
      cutCos G θ S * (1 - Real.cos t) + cutSin G θ S * Real.sin t) 0 := by
    simpa only [Function.comp_def, energy_shiftCut] using hpath
  exact (sinusoid_localMin_iff _ _ _).mp hs

private theorem singleton_cross_sum {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    (f : Fin n → Fin n → ℝ) (i : Fin n) :
    (∑ a : Fin n, ∑ b : Fin n,
      if a ∈ ({i} : Finset (Fin n)) ∧ b ∉ ({i} : Finset (Fin n)) ∧ G.Adj a b
      then f a b else 0) = ∑ b : Fin n, if G.Adj i b then f i b else 0 := by
  classical
  rw [Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro b hb
    by_cases ha : G.Adj i b
    · have hne : b ≠ i := by
        intro hbi
        subst b
        exact G.loopless i ha
      simp [ha, hne]
    · simp [ha]
  · intro a ha hne
    simp [hne]
  · simp

theorem cutCos_singleton {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    (θ : Phase n) (i : Fin n) :
    cutCos G θ {i} = ∑ j : Fin n, if G.Adj i j then Real.cos (θ i - θ j) else 0 := by
  unfold cutCos
  convert singleton_cross_sum G (fun a b => Real.cos (θ a - θ b)) i using 1
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  split_ifs <;> rfl

theorem cutSin_singleton {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    (θ : Phase n) (i : Fin n) :
    cutSin G θ {i} = ∑ j : Fin n, if G.Adj i j then Real.sin (θ i - θ j) else 0 := by
  unfold cutSin
  convert singleton_cross_sum G (fun a b => Real.sin (θ a - θ b)) i using 1
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  split_ifs <;> rfl

theorem localMinimum_vertex_conditions {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    {θ : Phase n} (h : IsLocalMinimum G θ) (i : Fin n) :
    (∑ j : Fin n, if G.Adj i j then Real.sin (θ i - θ j) else 0) = 0 ∧
    0 ≤ ∑ j : Fin n, if G.Adj i j then Real.cos (θ i - θ j) else 0 := by
  simpa only [cutSin_singleton, cutCos_singleton] using localMinimum_cut_conditions G h {i}

/-- Local minimality implies global minimality along every one-cut rotation,
because that restricted energy is a single sinusoid. This does not assert
global minimality on the full phase space. -/
theorem localMinimum_cut_rotation_global {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (S : Finset (Fin n)) (t : ℝ) :
    energy G θ ≤ energy G (shiftCut θ S t) := by
  rcases localMinimum_cut_conditions G h S with ⟨hs, hc⟩
  rw [energy_shiftCut, hs, zero_mul, add_zero]
  exact le_add_of_nonneg_right (mul_nonneg hc (sub_nonneg.mpr (Real.cos_le_one t)))

#print axioms energy_shiftCut
#print axioms localMinimum_cut_conditions
#print axioms localMinimum_vertex_conditions
#print axioms localMinimum_cut_rotation_global

end KuramotoCore
