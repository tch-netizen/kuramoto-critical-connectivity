import RayRowPacked

namespace KuramotoCore.Round12.Rays.RowCheck

theorem block_eq (f : Fin 8 → ℤ) : block f=∑i,weight i*f i := by
  rw [block]
  simp only [Fin.sum_univ_succ]
  change _=weight 0*f 0+(weight 1*f 1+(weight 2*f 2+(weight 3*f 3+
    (weight 4*f 4+(weight 5*f 5+(weight 6*f 6+(weight 7*f 7+0)))))))
  ring

theorem block_add (f g : Fin 8 → ℤ) :
    block (fun i=>f i+g i)=block f+block g := by
  simp only [block_eq,mul_add,Finset.sum_add_distrib]

theorem block_sub (f g : Fin 8 → ℤ) :
    block (fun i=>f i-g i)=block f-block g := by
  simp only [block_eq,mul_sub,Finset.sum_sub_distrib]

theorem block_mul (a : ℤ) (f : Fin 8 → ℤ) :
    block (fun i=>a*f i)=a*block f := by
  simp only [block_eq,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _=>mul_left_comm _ _ _)

theorem block_right (a : ℤ) (f : Fin 8 → ℤ) :
    block (fun i=>f i*a)=block f*a := by
  simp only [block_eq,Finset.sum_mul,mul_assoc]

def triform (w : Fin 7 → ℤ) (b : FourInt) (u : Fin 4 → FourInt) (e : ℤ)
    (v : FourInt) (d y : ℤ) (x : FourInt) (h z : ℤ) :=
  400000000*h*(2771600000000*w 0*y-10000*dot4 (fun q=>w (idx q)) v-5000*d*w 6)+
    (2771600000000*z*dot4 b v-5000*dot4 v (fun q=>dot4 (u q) x))-e*y*z

theorem third (w : Fin 7 → ℤ) (b : FourInt) (u : Fin 4 → FourInt) (e : ℤ)
    (v : FourInt) (d y : ℤ) (x : Fin 8 → FourInt) (h z : Fin 8 → ℤ) :
    block (fun i=>triform w b u e v d y (x i) (h i) (z i))=
    triform w b u e v d y (fun q=>block (fun i=>x i q)) (block h) (block z) := by
  simp only [triform,dot4,block_add,block_sub,block_mul,block_right]

theorem second (w : Fin 7 → ℤ) (b : FourInt) (u : Fin 4 → FourInt) (e : ℤ)
    (v : Fin 8 → FourInt) (d y : Fin 8 → ℤ) (x : FourInt) (h z : ℤ) :
    block (fun i=>triform w b u e (v i) (d i) (y i) x h z)=
    triform w b u e (fun q=>block (fun i=>v i q)) (block d) (block y) x h z := by
  simp only [triform,dot4,block_add,block_sub,block_mul,block_right]

theorem first (w : Fin 8 → Fin 7 → ℤ) (b : Fin 8 → FourInt) (u : Fin 8 → Fin 4 → FourInt)
    (e : Fin 8 → ℤ) (v : FourInt) (d y : ℤ) (x : FourInt) (h z : ℤ) :
    block (fun i=>triform (w i) (b i) (u i) (e i) v d y x h z)=
    triform (fun q=>block (fun i=>w i q)) (fun q=>block (fun i=>b i q))
      (fun q k=>block (fun i=>u i q k)) (block e) v d y x h z := by
  simp only [triform,dot4,block_add,block_sub,block_mul,block_right]

set_option maxHeartbeats 1200000

theorem term_triform (p : Fin 8 → Raw) (t : Fin 8) (lo hi : ℕ) (l : Fin 8) (a : Fin 4)
    (i j k : Fin 8) :
    term p t lo hi l a i j k-1=
    triform ((p i).W l a) (fun q=>(p i).c*(p i).a q) (fun q z=>(p i).c*(p i).P q z) 1
      (corner t lo hi j) (level lo hi j) 1 (corner t lo hi k) (level lo hi k) 1 := by
  unfold term charge linear triform dot4
  ring

theorem main_eq (p : Fin 8 → Raw) (t : Fin 8) (lo hi : ℕ) (l : Fin 8) (a : Fin 4) :
    mainBlock p t lo hi l a=block (fun i=>block (fun j=>block
      (fun k=>term p t lo hi l a i j k-1))) := by
  let v := corner t lo hi
  let d := level lo hi
  let y := fun _ : Fin 8=>(1:ℤ)
  let w := fun i=>(p i).W l a
  let b := fun i q=>(p i).c*(p i).a q
  let u := fun i q k=>(p i).c*(p i).P q k
  simp_rw [term_triform]
  have hk (i j) := third (w i) (b i) (u i) (y i) (v j) (d j) (y j) v d y
  have hj (i) := second (w i) (b i) (u i) (y i) v d y (fun q=>block (fun i=>v i q)) (block d) (block y)
  symm
  refine Eq.trans ?_ (first w b u y (fun q=>block (fun i=>v i q)) (block d) (block y)
    (fun q=>block (fun i=>v i q)) (block d) (block y))
  apply congrArg block
  funext i
  refine Eq.trans ?_ (hj i)
  apply congrArg block
  exact funext (hk i)

end KuramotoCore.Round12.Rays.RowCheck

#print axioms KuramotoCore.Round12.Rays.RowCheck.main_eq
