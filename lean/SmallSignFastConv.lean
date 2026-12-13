import SmallSignFastWord

namespace KuramotoCore.Round12.SmallSign.Fast
open Finset

variable {a b : Vec} {d e : ℕ}

theorem Limited.conv (ha : Limited a d) (hb : Limited b e) :
    Limited (Fast.conv a b) (d+e) := by
  intro k hk
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  split
  · by_cases h : d < i.val
    · rw [ha _ h,zero_mul]
    · rw [hb j (by omega),mul_zero]
  · rfl

theorem um_conv (a b : Vec) : um (conv a b)≤um a*um b := by
  unfold um conv
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro i _
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro j _
  by_cases h : i.val+j.val < 21
  · let k : U := ⟨_,h⟩
    rw [sum_eq_single k]
    · exact le_of_eq (if_pos rfl)
    · exact fun x _ hx=>if_neg (fun h' => hx (Fin.ext h'.symm))
    · simp
  · rw [sum_eq_zero]
    · exact Nat.zero_le _
    · intro k _
      exact if_neg (by omega)

theorem uw_conv (ha : Limited a d) (hb : Limited b e) (h : d+e≤20) :
    uw (conv a b)=uw a*uw b := by
  unfold uw conv
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases hl : d < i.val
  · simp [ha i hl]
  by_cases hr : e < j.val
  · simp [hb j hr]
  let k : U := ⟨i.val+j.val,by omega⟩
  rw [sum_eq_single k]
  · rw [if_pos (show i.val+j.val=k.val from rfl)]
    dsimp [k]
    rw [pow_add]
    ring
  · intro x _ hx
    rw [if_neg (show i.val+j.val≠x.val from fun h' => hx (Fin.ext h'.symm)),zero_mul]
  · simp

#print axioms Limited.conv
#print axioms um_conv
#print axioms uw_conv

end KuramotoCore.Round12.SmallSign.Fast
