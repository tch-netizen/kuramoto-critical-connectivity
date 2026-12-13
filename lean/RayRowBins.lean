import RayRowWord
import RayRowClasses
import RayRowSize

namespace KuramotoCore.Round12.Rays.RowCheck
open RaySign

variable {r s : ℕ}

def total (f : Pair r s → ℤ) := ∑x,(B:ℤ)^token x*f x

theorem total_eq (hr : r≤1) (hs : s≤2) (f : Pair r s → ℤ) :
    total f=zword (fun p=>grouped f (code p).val) := by
  unfold total zword grouped
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun (p : Idx) x=>(B:ℤ)^(code p).val*
    (if token x=(code p).val then f x else 0))]
  apply Finset.sum_congr rfl
  intro x _
  let e : Fin 625 := ⟨token x,key_lt hr hs x.1 x.2⟩
  rw [Finset.sum_eq_single (code.symm e)]
  · rw [code.apply_symm_apply,if_pos (show token x=e.val from rfl)]
  · intro p _ hp
    rw [if_neg,mul_zero]
    intro h
    apply hp
    exact code.eq_symm_apply.mpr (Fin.ext h.symm)
  · simp

theorem pairs_size (hr : r≤1) (hs : s≤2) : Fintype.card (Pair r s)≤8192 := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun]
  simp only [Fintype.card_fin]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (show r+3≤4 by omega))
    (Nat.pow_le_pow_right (by decide) (show s+3≤5 by omega))

theorem grouped_small (hr : r≤1) (hs : s≤2)
    {f : Pair r s → ℤ} (h : ∀x,Fits (f x) 200) (k : ℕ) : Fits (grouped f k) 220 := by
  have hcard : (Fintype.card (Pair r s):ℤ)≤8192 := by exact_mod_cast pairs_size hr hs
  unfold Fits grouped
  calc
    _ ≤ ∑x : Pair r s, |if token x=k then f x else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑_ : Pair r s, (2:ℤ)^200 := by
      apply Finset.sum_le_sum
      intro x _
      split
      · exact h x
      · rw [abs_zero]
        positivity
    _ = (Fintype.card (Pair r s):ℤ)*2^200 := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ 8192*(2:ℤ)^200 := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ _ := by decide +kernel

theorem test_sym (hr : r≤1) (hs : s≤2) (f : Pair r s → ℤ)
    (hb : ∀x,Fits (f x-1) 200) (ht : test (total (fun x=>f x-1))=true) (x : Pair r s) :
    0<sym f x := by
  apply sym_pos x hr
  rw [total_eq hr hs] at ht
  let e : Fin 625 := ⟨token x,key_lt hr hs x.1 x.2⟩
  have hp := zword_nonneg _ (fun _=>grouped_small hr hs hb _) ht (code.symm e)
  rw [code.apply_symm_apply] at hp
  exact hp

end KuramotoCore.Round12.Rays.RowCheck

#print axioms KuramotoCore.Round12.Rays.RowCheck.test_sym
