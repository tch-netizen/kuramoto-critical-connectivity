import RaysForm

namespace KuramotoCore.Round12.Rays.RowCheck
open SectorTrial Current

abbrev FourInt := Fin 4 → ℤ

def mass (x y z : ℤ) : FourInt :=
  ![100000000+2*x+z,100000000+2*y-z,100000000-2*x+z,100000000-2*y-z]

def node (j : Fin 8) (i : Fin 4) (l : ℕ) : FourInt :=
  let m := 2471000+17500*(l:ℤ)
  let y := 3881000+35500*(l:ℤ)
  let z := 22840000+50000*(l:ℤ)
  let o := mass 0 0 0
  let t := mass m m 0
  let r := mass 2470000 2470000 0
  let q := mass 4568000 0 (-4568000)
  let h := mass 0 y (-y)
  let g := mass y 0 y
  let e := mass (2*m) 0 (-(2*m))
  let p := mass 0 0 (-z)
  let u := mass 0 y (-z)
  let v := mass (2*m) 0 (-z)
  ![![o,h,r,e],![r,h,t,e],![o,g,r,e],![r,g,t,e],
    ![o,h,q,p],![q,h,e,p],![h,e,p,u],![e,p,u,v]] j i

def edge (lo hi : ℕ) (i : Fin 8) := if i.val<4 then lo else hi
def level (lo hi : ℕ) (i : Fin 8) : ℤ := 100000*edge lo hi i

def corner (j : Fin 8) (lo hi : ℕ) (i : Fin 8) : FourInt :=
  node j ⟨i.val%4,by omega⟩ (edge lo hi i)

theorem mass_cast (x y z : ℤ) (p : Point)
    (hx : (x:ℝ)=100000000*p.x) (hy : (y:ℝ)=100000000*p.y) (hz : (z:ℝ)=100000000*p.z)
    (k : Fin 4) : ((mass x y z k:ℤ):ℝ)=400000000*asMass p k := by
  fin_cases k
  · change (((100000000+2*x+z:ℤ):ℝ))=400000000*((1+2*p.x+p.z)/4)
    push_cast
    rw [hx,hz]
    ring
  · change (((100000000+2*y-z:ℤ):ℝ))=400000000*((1+2*p.y-p.z)/4)
    push_cast
    rw [hy,hz]
    ring
  · change (((100000000-2*x+z:ℤ):ℝ))=400000000*((1-2*p.x+p.z)/4)
    push_cast
    rw [hx,hz]
    ring
  · change (((100000000-2*y-z:ℤ):ℝ))=400000000*((1-2*p.y-p.z)/4)
    push_cast
    rw [hy,hz]
    ring

set_option maxHeartbeats 3600000

theorem node_cast (j : Fin 8) (i : Fin 4) (l : ℕ) (k : Fin 4) :
    ((node j i l k:ℤ):ℝ)=400000000*asMass (atlas j i (l/1000)) k := by
  fin_cases j <;> fin_cases i
  all_goals
    simp only [node,SectorTrial.atlas,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceFinMk,Fin.isValue]
    apply mass_cast
    all_goals
      dsimp [B,R,S,H₁,H₂,M,E,P,U,V,X₂,Y₂,Z]
      push_cast
      ring

theorem edge_eq (lo hi : ℕ) (i : Fin 8) :
    (edge lo hi i:ℝ)/1000=heights (lo/1000) (hi/1000) i := by
  unfold edge heights
  split <;> rfl

theorem level_eq (lo hi : ℕ) (i : Fin 8) :
    (level lo hi i:ℝ)=100000000*heights (lo/1000) (hi/1000) i := by
  rw [←edge_eq,level]
  push_cast
  ring

theorem corner_eq (j : Fin 8) (lo hi : ℕ) (i : Fin 8) (k : Fin 4) :
    (corner j lo hi i k:ℝ)=400000000*asMass (onGrid (lo/1000) (hi/1000) (atlas j) i) k := by
  rw [corner,node_cast,edge_eq]
  rfl

end KuramotoCore.Round12.Rays.RowCheck

#print axioms KuramotoCore.Round12.Rays.RowCheck.corner_eq
