import CubicNecessity
import GraphStructure

open scoped BigOperators

namespace KuramotoCore.QuarterSupport

open HessianSufficiency

noncomputable def quarterCos : Fin 4 → ℝ := ![1, 0, -1, 0]
noncomputable def quarterSin : Fin 4 → ℝ := ![0, 1, 0, -1]
noncomputable def pairCos (a b : Fin 4) : ℝ :=
  quarterCos a * quarterCos b + quarterSin a * quarterSin b
noncomputable def pairSin (a b : Fin 4) : ℝ :=
  quarterSin a * quarterCos b - quarterCos a * quarterSin b

/-- The four real rank functions obtained by choosing each quarter point as origin. -/
noncomputable def rank : Fin 4 → Fin 4 → ℝ :=
  ![![0,1,2,3], ![3,0,1,2], ![2,3,0,1], ![1,2,3,0]]

theorem scalar_hessian_nonpos (a b r : Fin 4) :
    pairCos a b * (rank r a - rank r b)^2 ≤ 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases r <;>
    norm_num [pairCos, quarterCos, quarterSin, rank]

theorem scalar_energy_identity (a b : Fin 4) :
    24 * (1-pairCos a b) = ∑ r : Fin 4,
      (-pairSin a b * (rank r a-rank r b)^3 +
        pairSin a b * (rank r a-rank r b) -
        3 * (pairCos a b * (rank r a-rank r b)^2)) := by
  fin_cases a <;> fin_cases b <;>
    norm_num [pairCos, pairSin, quarterCos, quarterSin, rank,
      Fin.sum_univ_succ]

theorem hessian_rank_nonpos {n : ℕ} (G : Graph n) (θ : Phase n)
    (label : Fin n → Fin 4)
    (hcos : ∀ i j, Real.cos (θ i-θ j) = pairCos (label i) (label j)) (r : Fin 4) :
    hessianForm G θ (fun i => rank r (label i)) ≤ 0 := by
  classical
  unfold hessianForm
  apply Finset.sum_nonpos
  intro i hi
  apply Finset.sum_nonpos
  intro j hj
  split_ifs
  · rw [hcos]
    exact scalar_hessian_nonpos _ _ _
  · exact le_rfl

theorem energy_identity {n : ℕ} (G : Graph n) (θ : Phase n)
    (label : Fin n → Fin 4)
    (hcos : ∀ i j, Real.cos (θ i-θ j) = pairCos (label i) (label j))
    (hsin : ∀ i j, Real.sin (θ i-θ j) = pairSin (label i) (label j)) :
    24 * energy G θ = ∑ r : Fin 4,
      (cubicForm G θ (fun i => rank r (label i)) +
        linearForm G θ (fun i => rank r (label i)) -
        3*hessianForm G θ (fun i => rank r (label i))) := by
  classical
  let f := fun (r : Fin 4) (i j : Fin n) =>
    if i < j ∧ G.Adj i j then
      -Real.sin (θ i-θ j)*(rank r (label i)-rank r (label j))^3 +
      Real.sin (θ i-θ j)*(rank r (label i)-rank r (label j)) -
      3*(Real.cos (θ i-θ j)*(rank r (label i)-rank r (label j))^2)
    else 0
  have hrow (r : Fin 4) :
      cubicForm G θ (fun i => rank r (label i)) +
      linearForm G θ (fun i => rank r (label i)) -
      3*hessianForm G θ (fun i => rank r (label i)) =
      ∑ i : Fin n, ∑ j : Fin n, f r i j := by
    unfold cubicForm linearForm hessianForm
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [f]
    split_ifs <;> ring
  simp_rw [hrow]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (f := fun (r : Fin 4) (j : Fin n) => f r _ j)]
  unfold energy
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  dsimp [f]
  split_ifs with ha
  · simp only [hcos, hsin]
    exact scalar_energy_identity (label i) (label j)
  · simp

theorem energy_zero_of_localMinimum {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (label : Fin n → Fin 4)
    (hcos : ∀ i j, Real.cos (θ i-θ j) = pairCos (label i) (label j))
    (hsin : ∀ i j, Real.sin (θ i-θ j) = pairSin (label i) (label j)) :
    energy G θ = 0 := by
  classical
  have hH (r : Fin 4) : hessianForm G θ (fun i => rank r (label i)) = 0 :=
    le_antisymm (hessian_rank_nonpos G θ label hcos r)
      (localMinimum_hessian_nonneg G h _)
  have hC (r : Fin 4) : cubicForm G θ (fun i => rank r (label i)) = 0 :=
    localMinimum_cubic_eq_zero_of_hessian_zero G h _ (hH r)
  have hL (r : Fin 4) : linearForm G θ (fun i => rank r (label i)) = 0 :=
    linearForm_eq_zero G θ _ (fun i => (localMinimum_vertex_conditions G h i).1)
  have he := energy_identity G θ label hcos hsin
  simp only [hH, hC, hL, add_zero, mul_zero, sub_zero, Finset.sum_const_zero] at he
  linarith

noncomputable def angle (a : Fin 4) : ℝ := (a.val : ℝ) * (Real.pi/2)

theorem angle_trig (a : Fin 4) :
    Real.cos (angle a) = quarterCos a ∧ Real.sin (angle a) = quarterSin a := by
  have hp : (3 : ℝ) * (Real.pi/2) = Real.pi + Real.pi/2 := by ring
  have hp2 : (2 : ℝ) * (Real.pi/2) = Real.pi := by ring
  fin_cases a <;> norm_num [angle, quarterCos, quarterSin, hp, hp2,
    Real.cos_add, Real.sin_add]

/-- Membership in one rotated set of fourth roots of unity, with arbitrary real lifts. -/
def Supported {n : ℕ} (θ : Phase n) : Prop :=
  ∃ α : ℝ, ∃ label : Fin n → Fin 4, ∃ k : Fin n → ℤ,
    ∀ i, θ i = α + angle (label i) + (2*Real.pi)*(k i : ℝ)

theorem pair_trig_of_lifts {n : ℕ} (θ : Phase n) (α : ℝ)
    (label : Fin n → Fin 4) (k : Fin n → ℤ)
    (hθ : ∀ i, θ i = α + angle (label i) + (2*Real.pi)*(k i : ℝ))
    (i j : Fin n) :
    Real.cos (θ i-θ j) = pairCos (label i) (label j) ∧
    Real.sin (θ i-θ j) = pairSin (label i) (label j) := by
  have he : θ i-θ j = angle (label i)-angle (label j) +
      ((k i-k j : ℤ) : ℝ)*(2*Real.pi) := by
    rw [hθ i, hθ j]
    push_cast
    ring
  rw [he, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
    Real.cos_sub, Real.sin_sub]
  simp only [(angle_trig _).1, (angle_trig _).2, pairCos, pairSin, and_self]

/-- On any graph, a local minimum supported on four quarter phases is a global minimum. -/
theorem energy_zero_of_supported_localMinimum {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (hs : Supported θ) : energy G θ = 0 := by
  obtain ⟨α, label, k, hk⟩ := hs
  exact energy_zero_of_localMinimum G h label
    (fun i j => (pair_trig_of_lifts θ α label k hk i j).1)
    (fun i j => (pair_trig_of_lifts θ α label k hk i j).2)

/-- No density assumption is needed at the four-phase support endpoint. -/
theorem synchronous_of_supported_localMinimum {n : ℕ} (G : Graph n)
    (hG : G.Preconnected) {θ : Phase n} (h : IsLocalMinimum G θ)
    (hs : Supported θ) : Synchronous θ :=
  (energy_eq_zero_iff_synchronous_of_preconnected G hG θ).mp
    (energy_zero_of_supported_localMinimum G h hs)

theorem localMinimum_iff_synchronous_of_supported {n : ℕ} (G : Graph n)
    (hG : G.Preconnected) (θ : Phase n) (hs : Supported θ) :
    IsLocalMinimum G θ ↔ Synchronous θ := by
  constructor
  · exact fun h => synchronous_of_supported_localMinimum G hG h hs
  · exact synchronous_isLocalMinimum G

theorem supported_of_integer_quarter_lifts {n : ℕ} (θ : Phase n) (α : ℝ)
    (m : Fin n → ℤ) (hm : ∀ i, θ i = α + (Real.pi/2)*(m i : ℝ)) :
    Supported θ := by
  let label : Fin n → Fin 4 := fun i => ⟨(m i % 4).toNat, by
    have h0 := Int.emod_nonneg (m i) (show (4 : ℤ) ≠ 0 by norm_num)
    have h4 := Int.emod_lt_of_pos (m i) (show (0 : ℤ) < 4 by norm_num)
    omega⟩
  refine ⟨α, label, fun i => m i / 4, ?_⟩
  intro i
  have hr : ((label i).val : ℤ) = m i % 4 := by
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  have he : m i = ((label i).val : ℤ) + 4 * (m i / 4) := by omega
  have heR : (m i : ℝ) = ((label i).val : ℝ) + 4 * ((m i / 4 : ℤ) : ℝ) := by
    exact_mod_cast he
  rw [hm i, heR]
  unfold angle
  ring

theorem synchronous_of_integer_quarter_lifts {n : ℕ} (G : Graph n)
    (hG : G.Preconnected) {θ : Phase n} (h : IsLocalMinimum G θ)
    (α : ℝ) (m : Fin n → ℤ) (hm : ∀ i, θ i = α + (Real.pi/2)*(m i : ℝ)) :
    Synchronous θ :=
  synchronous_of_supported_localMinimum G hG h
    (supported_of_integer_quarter_lifts θ α m hm)

/-- Fourfold synchrony is sufficient at a local minimum on a preconnected graph. -/
theorem synchronous_of_fourfold_synchronous {n : ℕ} (G : Graph n)
    (hG : G.Preconnected) {θ : Phase n} (h : IsLocalMinimum G θ)
    (h4 : Synchronous (fun i => 4*θ i)) : Synchronous θ := by
  classical
  by_cases hn : n = 0
  · subst n
    intro i
    exact Fin.elim0 i
  · let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    choose m hm using fun i => h4 i i0
    apply synchronous_of_integer_quarter_lifts G hG h (θ i0) m
    intro i
    have hi := hm i
    dsimp at hi
    linarith

#print axioms energy_zero_of_localMinimum
#print axioms energy_zero_of_supported_localMinimum
#print axioms synchronous_of_supported_localMinimum
#print axioms localMinimum_iff_synchronous_of_supported
#print axioms synchronous_of_integer_quarter_lifts
#print axioms synchronous_of_fourfold_synchronous

end KuramotoCore.QuarterSupport
