import RayRowMark

namespace KuramotoCore.Round12.Rays.RowCheck
open Equiv

abbrev Pair (r s : ℕ) := (Fin (r+3) → Fin 4) × (Fin (s+3) → Fin 2)
abbrev Action (r s : ℕ) := Perm (Fin (r+3)) × Perm (Fin (s+3))

variable {r s : ℕ}

def token (x : Pair r s) := key x.1 x.2
def permute (g : Action r s) : Perm (Pair r s) where
  toFun x := (x.1 ∘ g.1,x.2 ∘ g.2)
  invFun x := (x.1 ∘ g.1.symm,x.2 ∘ g.2.symm)
  left_inv x := by simp [Function.comp_def]
  right_inv x := by simp [Function.comp_def]

theorem token_perm (g : Action r s) (x : Pair r s) : token (permute g x)=token x :=
  key_perm x.1 x.2 g.1 g.2

def grouped (f : Pair r s → ℤ) (k : ℕ) :=
  ∑x,if token x=k then f x else 0

def sym (f : Pair r s → ℤ) (x : Pair r s) :=
  ∑g : Action r s,f (permute g x)

theorem sym_eq (f : Pair r s → ℤ) {x y : Pair r s} (hr : r≤1) (hxy : token x=token y) :
    sym f x=sym f y := by
  obtain ⟨⟨π,hπ⟩,⟨σ,hσ⟩⟩ := key_class hr hxy
  have he : x=permute (π,σ) y := Prod.ext hπ hσ
  rw [he]
  exact Equiv.sum_comp (Equiv.mulLeft (π,σ)) (fun g : Action r s=>f (permute g y))

theorem grouped_sym (f : Pair r s → ℤ) (k : ℕ) :
    grouped (sym f) k = ∑_g : Action r s, grouped f k := by
  unfold grouped sym
  have hw (x : Pair r s) : (if token x=k then ∑g : Action r s,f (permute g x) else 0)=
      ∑g : Action r s,if token x=k then f (permute g x) else 0 := by
    by_cases h : token x=k <;> simp [h]
  simp_rw [hw]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  simpa only [token_perm] using
    Equiv.sum_comp (permute g) (fun x=>if token x=k then f x else 0)

theorem sym_pos {f : Pair r s → ℤ} (x : Pair r s) (hr : r≤1)
    (hf : 0≤grouped (fun y=>f y-1) (token x)) :
    0<sym f x := by
  have hp : 0<grouped f (token x) := by
    apply hf.trans_lt
    unfold grouped
    apply Finset.sum_lt_sum
    · intro i _
      by_cases h : token i=token x <;> simp [h]
    · exact ⟨x,Finset.mem_univ x,by simp⟩
  have hh : 0<grouped (sym f) (token x) := by
    rw [grouped_sym]
    exact Finset.sum_pos (fun _ _=>hp) Finset.univ_nonempty
  apply lt_of_not_ge
  intro he
  apply not_le.mpr hh
  unfold grouped
  apply Finset.sum_nonpos
  intro y _
  split
  · rename_i h
    exact (sym_eq f hr h).trans_le he
  · exact le_rfl

end KuramotoCore.Round12.Rays.RowCheck

#print axioms KuramotoCore.Round12.Rays.RowCheck.sym_pos
