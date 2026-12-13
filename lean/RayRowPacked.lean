import RayRowCost
import RaySignMask

namespace KuramotoCore.Round12.Rays.RowCheck
open RaySign

def label (i : Fin 4) : ℕ := ![0,1,5,25] i
def altitude (h : Fin 2) : ℕ := 101*h.val
def mark (i : Fin 8) : ℕ := label ⟨i.val%4,by omega⟩ + 101*(i.val/4)
def weight (i : Fin 8) : ℤ := ((1:ℕ) <<< (K*mark i) : ℕ)
def boost (r s : ℕ) : ℤ :=
  (1+weight 1+weight 2+weight 3)^r*(1+weight 4)^s

def block (f : Fin 8 → ℤ) : ℤ :=
  weight 0*f 0+weight 1*f 1+weight 2*f 2+weight 3*f 3+
  weight 4*f 4+weight 5*f 5+weight 6*f 6+weight 7*f 7

def mainBlock (p : Fin 8 → Raw) (t : Fin 8) (lo hi : ℕ) (l : Fin 8) (a : Fin 4) :=
  let y := block (fun _=>1)
  let d := block (level lo hi)
  let v := fun q=>block (fun i=>corner t lo hi i q)
  let w := fun q=>block (fun i=>(p i).W l a q)
  let b := fun q=>block (fun i=>(p i).c*(p i).a q)
  let u := fun q k=>block (fun i=>(p i).c*(p i).P q k)
  400000000*d*(2771600000000*w 0*y-10000*dot4 (fun q=>w (idx q)) v-5000*d*w 6)+
    (2771600000000*y*dot4 b v-5000*dot4 v (fun q=>dot4 (u q) v))-y*y*y

def test (x : ℤ) : Bool :=
  (((x+signBit).toNat &&& signBit) == signBit)

def packed (p : Fin 8 → Raw) (t : Fin 8) (lo hi r s : ℕ) (l : Fin 8) (a : Fin 4) :=
  test (boost r s*mainBlock p t lo hi l a)

theorem weight_eq (i : Fin 8) : weight i=(B:ℤ)^mark i := by
  rw [weight,B_eq,Nat.shiftLeft_eq,one_mul,pow_mul]
  push_cast
  rfl

end KuramotoCore.Round12.Rays.RowCheck

#print axioms KuramotoCore.Round12.Rays.RowCheck.weight_eq
