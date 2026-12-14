import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cubic test on the contracted oriented component graph

The form uses the sign appropriate for the third derivative of the Kuramoto
energy at a square. Balance forces trace zero in unweighted component
coordinates. The proof uses basis sums and differences, so does not need a
spectral theorem. Finally we remove the physical weighted mean.
-/

noncomputable section
namespace Dynamics.SquareForm

variable {ι : Type*} [Fintype ι]

private def bil (A : ι → ι → ℝ) (u v : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * ((u j - u i) * (v j - v i))

private theorem bil_combination (A : ι → ι → ℝ) (u v : ι → ℝ) (t : ℝ) :
    bil A (fun i => u i + t*v i) (fun i => u i + t*v i) =
      bil A u u + (2*t)*bil A u v + t^2*bil A v v := by
  simp only [bil, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

section Basis

variable [DecidableEq ι]

private def unitAt (k i : ι) : ℝ := if i = k then 1 else 0

private theorem bil_unitAt (A : ι → ι → ℝ) (k : ι) (v : ι → ℝ) :
    bil A (unitAt k) v = ∑ j, (A k j + A j k) * (v k - v j) := by
  calc
    _ = ∑ i, ∑ j, ((if i = k then A i j * (v i - v j) else 0) +
                     (if j = k then A i j * (v j - v i) else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hi : i = k <;> by_cases hj : j = k <;>
        simp [unitAt, hi, hj]
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      simp [add_mul, Finset.sum_add_distrib]

private theorem diag (A : ι → ι → ℝ) (h : ∀ i, A i i = 0) (k : ι) :
    bil A (unitAt k) (unitAt k) = ∑ j, (A k j + A j k) := by
  rw [bil_unitAt]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = k
  · subst j
    simp [h]
  · simp [unitAt, hj]

private theorem off_diag (A : ι → ι → ℝ) (a b : ι) (hab : a ≠ b) :
    bil A (unitAt a) (unitAt b) = -(A a b + A b a) := by
  rw [bil_unitAt]
  simp [unitAt, hab, mul_ite]

private theorem edge_vanishes (A : ι → ι → ℝ) (h : ∀ i, A i i = 0)
    (total : (∑ i, ∑ j, A i j) = 0) (hn : ∀ v, bil A v v ≤ 0)
    (a b : ι) (hab : a ≠ b) : A a b + A b a = 0 := by
  have tr : (∑ i, bil A (unitAt i) (unitAt i)) = 0 := by
    simp only [diag A h, Finset.sum_add_distrib]
    rw [total, Finset.sum_comm, total, add_zero]
  have hz (i : ι) : bil A (unitAt i) (unitAt i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonpos (fun k _ => hn (unitAt k))).mp tr i
      (Finset.mem_univ i)
  have ht (t : ℝ) : (2*t)*(-(A a b + A b a)) ≤ 0 := by
    have hp := hn (fun i => unitAt a i + t*unitAt b i)
    rw [bil_combination, hz, hz, off_diag A a b hab] at hp
    simpa only [zero_add, mul_zero, add_zero] using hp
  linarith only [ht 1, ht (-1)]

end Basis

private theorem total_zero (m : ι → ι → ℝ) (e : ι → ℝ)
    (hbal : ∀ a, (∑ b, m a b) = ∑ b, m b a) :
    (∑ a, ∑ b, m a b * (e b - e a)) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, sub_eq_zero]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_mul, ← Finset.sum_mul, hbal]

/-- A nonconstant direction on a connected oriented component graph has
a negative cubic test. Only one edge on which the two values differ is needed. -/
theorem negative (m : ι → ι → ℝ) (e : ι → ℝ)
    (hor : ∀ a b, m a b * m b a = 0)
    (hbal : ∀ a, (∑ b, m a b) = ∑ b, m b a)
    (hedge : ∃ a b, m a b ≠ 0 ∧ e b ≠ e a) :
    ∃ h : ι → ℝ, -(∑ a, ∑ b, m a b * (e b - e a) * (h b - h a)^2) < 0 := by
  classical
  let A := fun a b => m a b * (e b - e a)
  by_contra h
  have hn (v : ι → ℝ) : bil A v v ≤ 0 := by
    have ht := le_of_not_gt (fun hv => h ⟨v, hv⟩)
    simpa only [bil, A, sq, neg_nonneg] using ht
  obtain ⟨a,b,hm,he⟩ := hedge
  have hab : a ≠ b := fun h => he (congrArg e h.symm)
  have hrev := (mul_eq_zero.mp (hor a b)).resolve_left hm
  have hz := edge_vanishes A (fun i => by simp [A]) (total_zero m e hbal) hn a b hab
  apply mul_ne_zero hm (sub_ne_zero.mpr he)
  simpa only [A, hrev, zero_mul, add_zero] using hz

/-- The same negative test obeys the physical mean-zero constraint after
subtracting a constant. This correction does not change the energy test. -/
theorem negative_centered (m : ι → ι → ℝ) (e : ι → ℝ)
    (hor : ∀ a b, m a b * m b a = 0)
    (hbal : ∀ a, (∑ b, m a b) = ∑ b, m b a)
    (hedge : ∃ a b, m a b ≠ 0 ∧ e b ≠ e a)
    (w : ι → ℝ) (hw : (∑ a, w a) ≠ 0) :
    ∃ h : ι → ℝ, (∑ a, w a * h a) = 0 ∧
      -(∑ a, ∑ b, m a b * (e b - e a) * (h b - h a)^2) < 0 := by
  obtain ⟨h, hh⟩ := negative m e hor hbal hedge
  let c := (∑ a, w a * h a) / (∑ a, w a)
  refine ⟨fun a => h a - c, ?_, ?_⟩
  · simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ hw).symm
  · simpa only [sub_sub_sub_cancel_right] using hh

end Dynamics.SquareForm

#print axioms Dynamics.SquareForm.negative
#print axioms Dynamics.SquareForm.negative_centered
