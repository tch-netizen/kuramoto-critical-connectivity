import RayRowBlock
import RayRowBins

namespace KuramotoCore.Round12.Rays.RowCheck
open RaySign SectorTrial

variable {n m r s : ℕ}

def singles (w : Fin m → ℕ) (f : Fin m → ℤ) := ∑i,(RaySign.B:ℤ)^w i*f i

def words (w : Fin m → ℕ) (f : (Fin n → Fin m) → ℤ) :=
  ∑v,(RaySign.B:ℤ)^(∑i,w (v i))*f v

theorem singles_const (w : Fin m → ℕ) (x : ℤ) :
    singles w (fun _=>x)=singles w (fun _=>1)*x := by
  simp only [singles,Finset.sum_mul,mul_one]

theorem words_step (w : Fin m → ℕ) (f : (Fin (n+1) → Fin m) → ℤ) :
    words w f=singles w (fun i=>words w (fun v=>f (Fin.cons i v))) := by
  unfold words singles
  rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1)=>Fin m)),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change (RaySign.B:ℤ)^(∑j : Fin (n+1),w (Fin.cons (α:=fun _ : Fin (n+1)=>Fin m) i a j))*
    f (Fin.cons i a)=_
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,pow_add,mul_assoc]

theorem words_const (w : Fin m → ℕ) (x : ℤ) :
    words w (fun _ : Fin n → Fin m=>x)=singles w (fun _=>1)^n*x := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words_step]
    simp only [ih,singles_const w (singles w (fun _=>1)^n*x),pow_succ',mul_assoc]

theorem words_singles (w : Fin m → ℕ) (z : Fin r → ℕ)
    (f : (Fin n → Fin m) → Fin r → ℤ) :
    words w (fun v=>singles z (f v))=singles z (fun i=>words w (fun v=>f v i)) := by
  simp only [words,singles,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl (fun _ _=>mul_left_comm _ _ _)

def lower (i : Fin 8) : Fin 4 := ⟨i.val%4,by omega⟩
def upper (i : Fin 8) : Fin 2 := ⟨i.val/4,by omega⟩

theorem group_singles (f : Fin 4 → Fin 2 → ℤ) :
    singles label (fun i=>singles altitude (f i))=block (fun k=>f (lower k) (upper k)) := by
  let g := fun i j=>(RaySign.B:ℤ)^label i*((RaySign.B:ℤ)^altitude j*f i j)
  have hw (k : Fin 8) : weight k*f (lower k) (upper k)=g (lower k) (upper k) := by
    rw [weight_eq,show mark k=label (lower k)+altitude (upper k) from rfl,pow_add,mul_assoc]
  simp only [singles,Fin.sum_univ_four,Fin.sum_univ_two,mul_add,block,hw]
  change g 0 0+g 0 1+(g 1 0+g 1 1)+(g 2 0+g 2 1)+(g 3 0+g 3 1)=
    g 0 0+g 1 0+g 2 0+g 3 0+g 0 1+g 1 1+g 2 1+g 3 1
  ring

def mixed (f : (Fin n → Fin 4) → (Fin m → Fin 2) → ℤ) :=
  words label (fun v=>words altitude (f v))

theorem mixed_step (f : (Fin (n+1) → Fin 4) → (Fin (m+1) → Fin 2) → ℤ) :
    mixed f=block (fun k=>mixed (fun v u=>f (Fin.cons (lower k) v) (Fin.cons (upper k) u))) := by
  unfold mixed
  rw [words_step label]
  simp_rw [words_step altitude]
  have he (i : Fin 4) := words_singles label altitude
    (fun (v : Fin n → Fin 4) (j : Fin 2)=>words altitude
      (fun u : Fin m → Fin 2=>f (Fin.cons i v) (Fin.cons j u)))
  refine Eq.trans ?_ (group_singles
    (fun i j=>words label (fun v : Fin n → Fin 4=>words altitude
      (fun u : Fin m → Fin 2=>f (Fin.cons i v) (Fin.cons j u)))))
  exact congrArg (singles label) (funext he)

theorem mixed_const (x : ℤ) :
    mixed (fun (_ : Fin r → Fin 4) (_ : Fin s → Fin 2)=>x)=boost r s*x := by
  have hw : singles label (fun _=>1)=1+weight 1+weight 2+weight 3 := by
    simp only [singles,Fin.sum_univ_four,mul_one,weight_eq,
      show label 0=0 from rfl,pow_zero]
    rfl
  have hz : singles altitude (fun _=>1)=1+weight 4 := by
    simp only [singles,Fin.sum_univ_two,mul_one,weight_eq,
      show altitude 0=0 from rfl,pow_zero]
    rfl
  simp only [mixed,words_const,hw,hz,boost,mul_assoc]

theorem total_mixed (f : Pair r s → ℤ) :
    total f=mixed (fun v u=>f (v,u)) := by
  unfold total mixed words token key
  rw [Fintype.sum_prod_type]
  simp only [pow_add,Finset.mul_sum,mul_assoc]

end KuramotoCore.Round12.Rays.RowCheck

#print axioms KuramotoCore.Round12.Rays.RowCheck.mixed_step
#print axioms KuramotoCore.Round12.Rays.RowCheck.total_mixed
