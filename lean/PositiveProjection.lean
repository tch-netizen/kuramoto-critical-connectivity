import MeanField
import GraphStructure

namespace KuramotoCore

/-- A maximum principle for a positive weighted equilibrium on a connected graph. -/
theorem ratio_constant_of_positive_equilibrium {n : ℕ} (G : Graph n)
    [DecidableRel G.Adj] (hG : G.Preconnected) (x y : Fin n → ℝ)
    (hx : ∀ i, 0 < x i)
    (heq : ∀ i, (∑ j : Fin n, if G.Adj i j then
      y i * x j - x i * y j else 0) = 0) :
    ∀ i j, y i / x i = y j / x j := by
  classical
  intro i j
  let r : Fin n → ℝ := fun v => y v / x v
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image Finset.univ r
    (show (Finset.univ : Finset (Fin n)).Nonempty from ⟨i, Finset.mem_univ i⟩)
  have hbound (v : Fin n) : r v ≤ r k := hmax v (Finset.mem_univ v)
  have hid (u v : Fin n) :
      y u * x v - x u * y v = x u * x v * (r u - r v) := by
    dsimp [r]
    field_simp [ne_of_gt (hx u), ne_of_gt (hx v)]
  have hprop {u v : Fin n} (hu : r u = r k) (huv : G.Adj u v) : r v = r k := by
    have hnonneg (w : Fin n) : 0 ≤
        (if G.Adj u w then y u * x w - x u * y w else 0) := by
      split_ifs
      · rw [hid]
        exact mul_nonneg (mul_pos (hx u) (hx w)).le (by rw [hu]; exact sub_nonneg.mpr (hbound w))
      · exact le_rfl
    have hz := congrFun ((Fintype.sum_eq_zero_iff_of_nonneg hnonneg).mp (heq u)) v
    rw [if_pos huv, hid] at hz
    have hzero : r u - r v = 0 :=
      (mul_eq_zero.mp hz).resolve_left (ne_of_gt (mul_pos (hx u) (hx v)))
    linarith
  have hwalk {u v : Fin n} (p : G.Walk u v) : r u = r k → r v = r k := by
    induction p with
    | nil => exact id
    | cons huv p ih =>
      intro hu
      exact ih (hprop hu huv)
  have hall (v : Fin n) : r v = r k := by
    obtain ⟨p⟩ := hG k v
    exact hwalk p rfl
  exact (hall i).trans (hall j).symm

/-- A stationary configuration in an open phase semicircle synchronizes on a
connected graph, expressed without choosing branch cuts for the angles. -/
theorem synchronous_of_positive_projection {n : ℕ} (G : Graph n)
    [DecidableRel G.Adj] (hG : G.Preconnected) (θ : Phase n) (C S : ℝ)
    (hpos : ∀ i, 0 < C * Real.cos (θ i) + S * Real.sin (θ i))
    (hstat : ∀ i, (∑ j : Fin n, if G.Adj i j then
      Real.sin (θ i - θ j) else 0) = 0) : Synchronous θ := by
  classical
  let x : Fin n → ℝ := fun i => C * Real.cos (θ i) + S * Real.sin (θ i)
  let y : Fin n → ℝ := fun i => C * Real.sin (θ i) - S * Real.cos (θ i)
  have heq (i : Fin n) : (∑ j : Fin n, if G.Adj i j then
      y i * x j - x i * y j else 0) = 0 := by
    have hid (j : Fin n) : y i * x j - x i * y j =
        (C^2+S^2) * Real.sin (θ i - θ j) := by
      dsimp [x, y]; rw [Real.sin_sub]; ring
    have ht (j : Fin n) : (if G.Adj i j then y i * x j - x i * y j else 0) =
        (C ^ 2 + S ^ 2) * (if G.Adj i j then Real.sin (θ i - θ j) else 0) := by
      by_cases ha : G.Adj i j <;> simp [ha, hid]
    simp_rw [ht]
    rw [← Finset.mul_sum, hstat i, mul_zero]
  have hr := ratio_constant_of_positive_equilibrium G hG x y hpos heq
  by_cases hn : Nonempty (Fin n)
  · let k : Fin n := Classical.choice hn
    let q : ℝ := y k / x k
    have hy (i : Fin n) : y i = q * x i := by
      have hh : y i / x i = q := hr i k
      exact (div_eq_iff (ne_of_gt (hpos i))).mp hh
    apply synchronous_of_positive_field θ (C - q*S) (S + q*C)
    · intro i
      have hi := hpos i
      have hid : (C - q * S) * Real.cos (θ i) + (S + q * C) * Real.sin (θ i) =
          x i + q * y i := by
        dsimp [x, y]; ring
      rw [hid, hy]
      change 0 < x i + q * (q * x i)
      have hxx : 0 < x i := hi
      nlinarith [mul_nonneg (sq_nonneg q) hxx.le]
    · intro i
      have hi := hy i
      dsimp [x,y] at hi
      nlinarith
  · intro i j
    exact False.elim (hn ⟨i⟩)

#print axioms ratio_constant_of_positive_equilibrium
#print axioms synchronous_of_positive_projection

end KuramotoCore
