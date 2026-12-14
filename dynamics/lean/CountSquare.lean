import QuarterNeutral

/-!
# Countability of exact squares in unwrapped mean-zero coordinates

The integer winding number of each pair is a complete code after removing
the common rotation. There is no boundedness assumption on the phase lifts.
-/

open Finset Real
namespace Dynamics.Quarter
variable {n : ℕ}

theorem countable_fourth {E : Type*} (L : E → Phase n) (hinj : Function.Injective L)
    (hsum : ∀ x, ∑ i, L x i = 0) :
    Set.Countable {x : E | ∀ i j, cos (4*(L x i - L x j)) = 1} := by
  let S : Set E := {x | ∀ i j, cos (4*(L x i - L x j)) = 1}
  have h (x : S) (i j : Fin n) :
      ∃ k : ℤ, (k : ℝ) * (2 * π) = 4 * (L x i - L x j) :=
    (Real.cos_eq_one_iff _).mp (x.property i j)
  let code (x : S) (i j : Fin n) : ℤ := Classical.choose (h x i j)
  have hcode (x : S) (i j : Fin n) :
      (code x i j : ℝ) * (2 * π) = 4 * (L x i - L x j) :=
    Classical.choose_spec (h x i j)
  apply Set.countable_coe_iff.mp
  apply Function.Injective.countable (f := code)
  intro x y he
  apply Subtype.ext
  apply hinj
  funext i
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  have hd (j : Fin n) : L x i - L x j = L y i - L y j := by
    have hx := hcode x i j
    rw [he, hcode] at hx
    linarith only [hx]
  have hs : (∑ j, (L x i - L x j)) = ∑ j, (L y i - L y j) :=
    Finset.sum_congr rfl fun j _ => hd j
  simp only [sum_sub_distrib, hsum, sub_zero, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hs
  exact mul_left_cancel₀ hn hs

end Dynamics.Quarter

#print axioms Dynamics.Quarter.countable_fourth
