import BiregularGap
import Mathlib.Algebra.Group.Fin.Basic

open scoped BigOperators

namespace KuramotoCore.CyclicBiregular

variable {D : ℕ}

def weight (k : ℕ) (a b : Fin D) : ℝ := if (a+b).val<k then 1 else 0

theorem weight_nonneg (k : ℕ) (a b : Fin D) : 0≤weight k a b := by
  unfold weight
  split_ifs <;> norm_num

theorem weight_symm (k : ℕ) (a b : Fin D) : weight k a b=weight k b a := by
  unfold weight
  rw [add_comm]

theorem cutoff_sum {k : ℕ} (hk : k≤D) :
    (∑ a : Fin D, if a.val<k then (1:ℝ) else 0)=(k:ℝ) := by
  have hcard := Fintype.card_fin_lt_of_le hk
  rw [Fintype.card_subtype] at hcard
  simp only [← Finset.sum_filter,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  exact_mod_cast hcard

theorem weight_row [NeZero D] {k : ℕ} (hk : k≤D) (a : Fin D) :
    (∑ b, weight k a b)=(k:ℝ) := by
  have he := Equiv.sum_comp (Equiv.addLeft a) (fun b : Fin D => if b.val<k then (1:ℝ) else 0)
  change (∑ b, weight k a b)=(∑ b : Fin D, if b.val<k then (1:ℝ) else 0) at he
  exact he.trans (cutoff_sum hk)

theorem weight_col [NeZero D] {k : ℕ} (hk : k≤D) (b : Fin D) :
    (∑ a, weight k a b)=(k:ℝ) := by
  simp_rw [weight_symm k _ b]
  exact weight_row hk b

def expandedWeight {a b : ℕ} (k : ℕ) (x : Fin a × Fin D) (y : Fin b × Fin D) : ℝ :=
  weight k x.2 y.2

theorem expandedWeight_row [NeZero D] {a b k : ℕ} (hk : k≤D) (x : Fin a × Fin D) :
    (∑ y : Fin b × Fin D, expandedWeight k x y)=(b:ℝ)*(k:ℝ) := by
  unfold expandedWeight
  rw [Fintype.sum_prod_type]
  simp [weight_row hk]

theorem expandedWeight_col [NeZero D] {a b k : ℕ} (hk : k≤D) (y : Fin b × Fin D) :
    (∑ x : Fin a × Fin D, expandedWeight k x y)=(a:ℝ)*(k:ℝ) := by
  unfold expandedWeight
  rw [Fintype.sum_prod_type]
  simp [weight_col hk]

theorem expandedWeight_row_ratio [NeZero D] {a b k : ℕ} (hk : k≤D) (x : Fin a × Fin D) :
    (∑ y : Fin b × Fin D, expandedWeight k x y)=
      ((k:ℝ)/(D:ℝ))*(Fintype.card (Fin b × Fin D):ℝ) := by
  rw [expandedWeight_row hk]
  have hD : (D:ℝ)≠0 := by exact_mod_cast NeZero.ne D
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  field_simp
  ring

theorem expandedWeight_col_ratio [NeZero D] {a b k : ℕ} (hk : k≤D) (y : Fin b × Fin D) :
    (∑ x : Fin a × Fin D, expandedWeight k x y)=
      ((k:ℝ)/(D:ℝ))*(Fintype.card (Fin a × Fin D):ℝ) := by
  rw [expandedWeight_col hk]
  have hD : (D:ℝ)≠0 := by exact_mod_cast NeZero.ne D
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  field_simp
  ring

end KuramotoCore.CyclicBiregular

#print axioms KuramotoCore.CyclicBiregular.expandedWeight_row_ratio
#print axioms KuramotoCore.CyclicBiregular.expandedWeight_col_ratio
