import QuarterBridge
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The mean-zero Euclidean chart

The model tangent space uses the Euclidean metric, whereas Phase n uses the
sup norm. The coordinate map below is a linear inclusion. Its inner product
identity uses the Euclidean metric on H n and an explicit sum on Phase n.
-/

noncomputable section

open scoped InnerProductSpace
namespace Dynamics.Quarter

/-- Horizontal displacements for the quotient by a common phase. -/
def H (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {x | ∑ i, x i = 0}
  zero_mem' := by
    change ∑ _ : Fin n, (0 : ℝ) = 0
    simp
  add_mem' := by
    intro x y hx hy
    change ∑ i, x i = 0 at hx
    change ∑ i, y i = 0 at hy
    change ∑ i, (x i + y i) = 0
    rw [Finset.sum_add_distrib, hx, hy, add_zero]
  smul_mem' := by
    intro a x hx
    change ∑ i, x i = 0 at hx
    change ∑ i, (a * x i) = 0
    rw [← Finset.mul_sum, hx, mul_zero]

/-- Inclusion of horizontal displacements in phase coordinates. -/
def L (n : ℕ) : H n →ₗ[ℝ] Phase n :=
  (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv.toLinearMap.comp (H n).subtype

variable {n : ℕ}

theorem L_injective (n : ℕ) : Function.Injective (L n) := by
  intro x y h
  exact Subtype.ext ((EuclideanSpace.equiv (Fin n) ℝ).injective h)

theorem sum_L (x : H n) : ∑ i, L n x i = 0 := x.property

/-- Reinterpret a zero-sum coordinate vector in the Euclidean chart. -/
def ofZeroSum (v : Phase n) (hv : ∑ i, v i = 0) : H n :=
  ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm v, hv⟩

@[simp] theorem L_ofZeroSum (v : Phase n) (hv : ∑ i, v i = 0) :
    L n (ofZeroSum v hv) = v := rfl

theorem inner_eq_sum_L (x y : H n) :
    ⟪x, y⟫_ℝ = ∑ i, L n x i * L n y i := by
  change ⟪x.val, y.val⟫_ℝ = ∑ i, x.val i * y.val i
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply', conj_trivial]

/-- The Kuramoto velocity already has zero total torque. No projection
or subtraction from the physical force is required. -/
def torqueField (G : Graph n) (θ : Phase n) (x : H n) : H n :=
  ofZeroSum (torque G (θ + L n x)) (sum_torque G (θ + L n x))

@[simp] theorem L_torqueField (G : Graph n) (θ : Phase n) (x : H n) :
    L n (torqueField G θ x) = torque G (θ + L n x) := rfl

theorem inner_torqueField (G : Graph n) (θ : Phase n) (x v : H n) :
    ⟪v,torqueField G θ x⟫_ℝ = -first G (θ + L n x) (L n v) := by
  rw [inner_eq_sum_L, L_torqueField, first_eq_neg_dot_torque, neg_neg]

theorem realizes_of_torque {f : ChartFlow (H n)} {G : Graph n} {θ : Phase n}
    (hf : ∀ x i, L n (f.F x) i = torque G (θ + L n x) i) :
    Realizes f G θ (L n) where
  inj := L_injective n
  zeroSum := sum_L
  onto v hv := ⟨ofZeroSum v hv, rfl⟩
  force x v := by
    have h : f.F x = torqueField G θ x := L_injective n (funext (hf x))
    rw [h, inner_torqueField]

theorem realizes_of_torqueField {f : ChartFlow (H n)} {G : Graph n} {θ : Phase n}
    (hf : f.F = torqueField G θ) : Realizes f G θ (L n) := by
  apply realizes_of_torque
  intro x i
  rw [hf, L_torqueField]

#print axioms inner_torqueField
#print axioms realizes_of_torque
#print axioms realizes_of_torqueField

end Dynamics.Quarter
