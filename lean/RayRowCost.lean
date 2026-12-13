import RayRowNodes

namespace KuramotoCore.Round12.Rays.RowCheck
open SectorTrial Current Hull

def dot4 (v w : FourInt) : ℤ := v 0*w 0+v 1*w 1+v 2*w 2+v 3*w 3

def linear (w : Fin 7 → ℤ) (v : FourInt) (d : ℤ) :=
  2771600000000*w 0-10000*dot4 (fun i=>w (idx i)) v-5000*d*w 6

def charge (p : Raw) (v w : FourInt) :=
  (p.c:ℤ)*(2771600000000*dot4 p.a v-5000*dot4 v (fun i=>dot4 (p.P i) w))

def term (p : Fin 8 → Raw) (t : Fin 8) (lo hi : ℕ) (l : Fin 8) (a : Fin 4)
    (i j k : Fin 8) : ℤ :=
  400000000*level lo hi k*
    linear ((p i).W l a) (corner t lo hi j) (level lo hi j)+
    charge (p i) (corner t lo hi j) (corner t lo hi k)

theorem dot4_cast (v w : FourInt) (x y : Four) (a b : ℝ)
    (hx : ∀i,(v i:ℝ)=a*x i) (hy : ∀i,(w i:ℝ)=b*y i) :
    (dot4 v w:ℝ) = a*b*dotProduct x y := by
  simp only [dot4,Int.cast_add,Int.cast_mul,hx,hy,dotProduct,Fin.sum_univ_four]
  ring

theorem dot4_right (v w : FourInt) (y : Four)
    (hy : ∀i,(w i:ℝ)=400000000*y i) :
    (dot4 v w:ℝ) = 400000000*dotProduct (fun i=>(v i:ℝ)) y := by
  simpa only [one_mul] using
    dot4_cast v w (fun i=>(v i:ℝ)) y 1 400000000 (by simp) hy

theorem linear_cast (w : Fin 7 → ℤ) (v : FourInt) (d : ℤ) (x : Four) (D : ℝ)
    (hx : ∀i,(v i:ℝ)=400000000*x i) (hd : (d:ℝ)=100000000*D) :
    (linear w v d:ℝ)=400000000*10000*(6929/10000*(w 0:ℝ)-
      dotProduct (fun i=>(w (idx i):ℝ)) x-D*(1/8)*(w 6:ℝ)) := by
  unfold linear
  push_cast
  rw [hd,dot4_right _ _ _ hx]
  ring

theorem charge_cast (p : Raw) (v w : FourInt) (x y : Four)
    (hx : ∀i,(v i:ℝ)=400000000*x i) (hy : ∀i,(w i:ℝ)=400000000*y i) :
    (charge p v w:ℝ)=400000000^2*10000*100000000*
    (p.sheet.c*(6929/10000*dotProduct p.sheet.a x-
      dotProduct x (p.sheet.P.mulVec y)*(1/2))) := by
  have h (i : Fin 4) : (dot4 (p.P i) w:ℝ)=400000000*(p.sheet.P.mulVec y i) :=
    dot4_right _ _ _ hy
  unfold charge
  push_cast
  rw [dot4_right _ _ _ hx,dot4_cast _ _ _ _ _ _ hx h]
  change _=400000000^2*10000*100000000*
    (p.c/100000000*(6929/10000*dotProduct (fun i=>(p.a i:ℝ)) x-
      dotProduct x (p.sheet.P.mulVec y)*(1/2)))
  ring

noncomputable def unit (i z : Fin 8) : ℝ := if i=z then 1 else 0
noncomputable def scale : ℝ := 400000000^2*10000*100000000

theorem unit_nonnegative (i z : Fin 8) : 0≤unit i z := by
  unfold unit
  split <;> norm_num

theorem term_cast (p : Fin 8 → Raw) (t : Fin 8) (lo hi : ℕ) (l : Fin 8) (a : Fin 4)
    (i j k : Fin 8) :
    (term p t lo hi l a i j k:ℝ)=scale*
    rowCost (fun n=>(p n).sheet.profile) unit (6929/10000)
      (fun n=>asMass (onGrid (lo/1000) (hi/1000) (SectorTrial.atlas t) n))
      (heights (lo/1000) (hi/1000)) (fun n=>(p n).sheet.R l a) i j k := by
  unfold rowCost ws unit
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  unfold term
  push_cast
  rw [linear_cast _ _ _ _ _ (corner_eq t lo hi j) (level_eq lo hi j),level_eq,
    charge_cast _ _ _ _ _ (corner_eq t lo hi j) (corner_eq t lo hi k)]
  unfold Row.value scale
  dsimp only [Sheet.profile,Raw.sheet]
  ring

end KuramotoCore.Round12.Rays.RowCheck

#print axioms KuramotoCore.Round12.Rays.RowCheck.term_cast
