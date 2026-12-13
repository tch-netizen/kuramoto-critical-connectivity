import RayRowTape

namespace KuramotoCore.Round12.Rays.RowCheck
open SectorTrial

variable {r s : ℕ}

def pick (f : Fin 8 → Fin 8 → Fin 8 → ℤ) (x : Pair r s) :=
  f (slot (x.1 0) (x.2 0)) (slot (x.1 1) (x.2 1)) (slot (x.1 2) (x.2 2))

theorem slot_eq : ∀i,slot (lower i) (upper i)=i := by decide

theorem paired_block (r s : ℕ) (f : Fin 8 → Fin 8 → Fin 8 → ℤ) :
    total (pick (r:=r) (s:=s) f) =
      boost r s*block (fun i=>block (fun j=>block (fun k=>f i j k))) := by
  rw [total_mixed,mixed_step,←block_mul]
  apply congrArg block
  funext i
  rw [mixed_step,←block_mul]
  apply congrArg block
  funext j
  rw [mixed_step,←block_mul]
  apply congrArg block
  funext k
  change mixed (fun (_ : Fin r → Fin 4) (_ : Fin s → Fin 2)=>
    f (slot (lower i) (upper i)) (slot (lower j) (upper j)) (slot (lower k) (upper k)))=_
  rw [mixed_const,slot_eq,slot_eq,slot_eq]

theorem packed_pass (p : Fin 8 → Raw) (t : Fin 8) (lo hi r s : ℕ) (l : Fin 8) (a : Fin 4)
    (hr : r≤1) (hs : s≤2) (hb : Bounds p t lo hi)
    (h : packed p t lo hi r s l a=true) :
    RowPass (fun i=>(p i).sheet.profile) unit (6929/10000)
      (SectorTrial.atlas t) (lo/1000) (hi/1000) r s (fun i=>(p i).sheet.R l a) := by
  intro j u
  let f := term p t lo hi l a
  have he := paired_block r s (fun i j k=>f i j k-1)
  unfold f at he
  rw [←main_eq] at he
  have ht : test (total (fun x : Pair r s=>pick f x-1))=true := by
    exact (congrArg test he).trans h
  have hx := test_sym hr hs (pick f) (fun _=>term_bound hb l a _ _ _) ht (j,u)
  rw [sym,Fintype.sum_prod_type] at hx
  change 0<∑π : Equiv.Perm (Fin (r+3)),∑σ : Equiv.Perm (Fin (s+3)),
    term p t lo hi l a (slot (j (π 0)) (u (σ 0))) (slot (j (π 1)) (u (σ 1)))
      (slot (j (π 2)) (u (σ 2))) at hx
  have hy := Int.cast_pos (R:=ℝ) |>.mpr hx
  simp only [Int.cast_sum,term_cast,←Finset.mul_sum] at hy
  exact pos_of_mul_pos_right hy (show 0≤scale from by unfold scale; positivity)

theorem packed_covers (p : Fin 8 → Raw) (t : Fin 8) (lo hi r s : ℕ)
    (hlt : lo<hi) (hr : r≤1) (hs : s≤2)
    (h : ∀i,(p i).sheet.RationalTests)
    (hb : Bounds p t lo hi)
    (hrow : ∀l a,packed p t lo hi r s l a=true) :
    CoversRange (SectorTrial.atlas t) (lo/1000) (hi/1000) := by
  apply covers_of_rational_tests (r:=r) (s:=s) (fun i=>(p i).sheet) h unit unit_nonnegative _ t
  · exact fun l a=>packed_pass p t lo hi r s l a hr hs hb (hrow l a)
  · exact div_lt_div_of_pos_right (by exact_mod_cast hlt) (by norm_num)

end KuramotoCore.Round12.Rays.RowCheck

#print axioms KuramotoCore.Round12.Rays.RowCheck.packed_covers
