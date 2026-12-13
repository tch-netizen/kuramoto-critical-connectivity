import SectorPair

noncomputable section
namespace KuramotoCore.Round12.Rays
open SectorTrial hiding E
open Current Hull Arc.Digits

abbrev Side := Fin 4 × Bool

def atR (i : Side) (r : ℝ) : Ray := ⟨i.1,i.2,r⟩

def slot8 (i : Side) : Fin 8 := ⟨2*i.1.val+(if i.2 then 1 else 0),by split <;> omega⟩

def fi (i : Side) : Fin 4 → Fin 15 :=
  ![⟨i.1.val-1,by omega⟩,⟨3+i.1.val,by omega⟩,⟨7+i.1.val,by omega⟩,⟨11+i.1.val,by omega⟩]

def vi (i : Side) : Fin 3 → Fin 16 :=
  ![⟨i.1.val,by omega⟩,⟨4+(slot8 i).val,by omega⟩,⟨12+i.1.val,by omega⟩]

def fv (a : Ray) : Four := ![if a.k.val=0 then 0 else 1,a.S*a.C,a.S^2,a.sign*a.D]

def vv (a : Ray) : Fin 3 → ℝ := ![a.S*a.C*(a.C^2-a.S^2),a.D,a.sign*a.z*a.D]

set_option maxHeartbeats 1500000

theorem reduce_f (i : Side) (x : ℝ) (w : Fin 15 → ℝ) :
    dotProduct (atR i x).energy w=dotProduct (fv (atR i x)) (fun k=>w (fi i k)) := by
  obtain ⟨i,s⟩ := i
  fin_cases i <;> norm_num [dotProduct,Ray.energy,atR,fi,fv,Fin.sum_univ_succ] <;> rfl

theorem reduce_v (i : Side) (x : ℝ) (w : Fin 16 → ℝ) :
    dotProduct (atR i x).correction w=dotProduct (vv (atR i x)) (fun k=>w (vi i k)) := by
  obtain ⟨i,s⟩ := i
  cases s <;> fin_cases i <;>
    norm_num [dotProduct,Ray.correction,atR,vi,vv,Fin.sum_univ_succ,Ray.half,slot8] <;> rfl

def minor {m n : ℕ} (A : Fin n → Fin n → ℤ) (i j : Fin m → Fin n) :=
  fun a b=>A (i a) (j b)

theorem sparse_bil {m n : ℕ} (A : Fin n → Fin n → ℤ)
    {i j : Fin m → Fin n} {v w : Fin n → ℝ} {r s : Fin m → ℝ}
    (hi : ∀a,dotProduct v a=dotProduct r (fun k=>a (i k)))
    (hj : ∀a,dotProduct w a=dotProduct s (fun k=>a (j k))) :
    dotProduct v ((castEntries A).mulVec w)=
      dotProduct r ((castEntries (minor A i j)).mulVec s) := by
  rw [hi]
  apply congrArg (dotProduct r)
  funext k
  unfold Matrix.mulVec
  rw [dotProduct_comm,hj,dotProduct_comm]
  rfl

end KuramotoCore.Round12.Rays
end

#print axioms KuramotoCore.Round12.Rays.sparse_bil
