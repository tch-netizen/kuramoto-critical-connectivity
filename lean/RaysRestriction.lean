import RaysPhysical
import HullPSD

noncomputable section
namespace KuramotoCore.Round12.Rays
open SectorTrial hiding E
open Current Hull Arc.Digits

def omit3 (i : Fin 15) : Fin 16 := ⟨if i.val<3 then i.val else i.val+1,by split <;> omega⟩

def project (Q : Fin 16 → Fin 16 → ℤ) (i j : Fin 15) : ℤ :=
  Q (omit3 i) (omit3 j) - (if j.val<3 then Q (omit3 i) 3 else 0) -
    if i.val<3 then Q 3 (omit3 j) - (if j.val<3 then Q 3 3 else 0) else 0

set_option maxRecDepth 5000
set_option maxHeartbeats 3500000

theorem collapse (i : Fin 15) (w : Fin 16 → ℝ) :
    dotProduct (fun k=>inject k i) w=w (omit3 i)-(if i.val<3 then w 3 else 0) := by
  have he (a j : Fin 15) : (Pi.single a 1 : Fin 15 → ℝ) j=if j.val=a.val then 1 else 0 := by
    by_cases h : j=a
    · subst j
      simp
    · rw [Pi.single_eq_of_ne h,if_neg (fun he=>h (Fin.ext he))]
  simp only [dotProduct,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change (Pi.single ⟨0,by decide⟩ 1 : Fin 15 → ℝ) i * w 0 +
    ((Pi.single ⟨1,by decide⟩ 1 : Fin 15 → ℝ) i * w 1 +
    ((Pi.single ⟨2,by decide⟩ 1 : Fin 15 → ℝ) i * w 2 +
    ((-(Pi.single ⟨0,by decide⟩ 1 : Fin 15 → ℝ) i-(Pi.single ⟨1,by decide⟩ 1 : Fin 15 → ℝ) i-(Pi.single ⟨2,by decide⟩ 1 : Fin 15 → ℝ) i) * w 3 +
    ((Pi.single ⟨3,by decide⟩ 1 : Fin 15 → ℝ) i * w 4 +
    ((Pi.single ⟨4,by decide⟩ 1 : Fin 15 → ℝ) i * w 5 +
    ((Pi.single ⟨5,by decide⟩ 1 : Fin 15 → ℝ) i * w 6 +
    ((Pi.single ⟨6,by decide⟩ 1 : Fin 15 → ℝ) i * w 7 +
    ((Pi.single ⟨7,by decide⟩ 1 : Fin 15 → ℝ) i * w 8 +
    ((Pi.single ⟨8,by decide⟩ 1 : Fin 15 → ℝ) i * w 9 +
    ((Pi.single ⟨9,by decide⟩ 1 : Fin 15 → ℝ) i * w 10 +
    ((Pi.single ⟨10,by decide⟩ 1 : Fin 15 → ℝ) i * w 11 +
    ((Pi.single ⟨11,by decide⟩ 1 : Fin 15 → ℝ) i * w 12 +
    ((Pi.single ⟨12,by decide⟩ 1 : Fin 15 → ℝ) i * w 13 +
    ((Pi.single ⟨13,by decide⟩ 1 : Fin 15 → ℝ) i * w 14 +
    ((Pi.single ⟨14,by decide⟩ 1 : Fin 15 → ℝ) i * w 15)))))))))))))))=_
  simp only [he]
  fin_cases i <;> norm_num [omit3] <;> rfl

theorem project_eq (Q : Fin 16 → Fin 16 → ℤ) :
    inject.conjTranspose * (castEntries Q*inject)=castEntries (project Q) := by
  have he (k : Fin 16) (j : Fin 15) :
      (castEntries Q*inject) k j=(Q k (omit3 j):ℝ)-(if j.val<3 then (Q k 3:ℝ) else 0) := by
    rw [Matrix.mul_apply]
    change dotProduct (fun i=>(Q k i:ℝ)) (fun i=>inject i j)=_
    rw [dotProduct_comm,collapse]
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply,star_trivial]
  change dotProduct (fun k=>inject k i) (fun k=>(castEntries Q*inject) k j)=_
  rw [collapse]
  simp only [he,castEntries,project,Int.cast_sub,apply_ite (fun z : ℤ=>(z:ℝ)),Int.cast_zero]

theorem project_psd (p : Raw) (h : (castEntries (project p.Q)).PosSemidef) :
    (inject.conjTranspose * (p.sheet.Q*inject)).PosSemidef := by
  rw [←project_eq] at h
  exact h

end KuramotoCore.Round12.Rays
end

#print axioms KuramotoCore.Round12.Rays.project_psd
