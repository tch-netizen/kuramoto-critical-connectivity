import SmallSignDigits

namespace KuramotoCore.Round12.SmallSign
open Finset
set_option exponentiation.threshold 512

def rank (x left : Bool) (p : Idx) : ℕ :=
  if left then axis x p else deg x-axis x p

def bump {n : ℕ} (left : Bool) (i : Fin (n+1)) : Fin (n+1) :=
  ⟨if left then min n (i.val+1) else i.val-1,by split <;> omega⟩

def move (x left : Bool) (p : Idx) : Idx :=
  if x then (bump left p.1,p.2) else (p.1,bump left p.2)

theorem rank_le (x l : Bool) (p : Idx) : rank x l p≤deg x := by
  unfold rank
  have := axis_lt x p
  split <;> omega

theorem rank_move {x l : Bool} {p : Idx} (h : rank x l p<deg x) :
    rank x l (move x l p)=rank x l p+1 := by
  cases x <;> cases l <;> simp [deg,rank,axis,move,bump] at * <;> omega

theorem move_other (x l : Bool) (p : Idx) :
    axis (!x) (move x l p)=axis (!x) p := by
  cases x <;> rfl

theorem code_move_left {x : Bool} {p : Idx} (h : rank x true p<deg x) :
    K*(code (move x true p)).val=K*(code p).val+stride x := by
  cases x <;> simp [deg,rank,axis,move,bump,code_val,stride,K] at * <;> omega

theorem code_move_right {x : Bool} {p : Idx} (h : rank x false p<deg x) :
    K*(code p).val=K*(code (move x false p)).val+stride x := by
  cases x <;> simp [deg,rank,axis,move,bump,code_val,stride,K] at * <;> omega

def select (x l : Bool) (m : ℕ) (a : Mat) : Mat :=
  fun p=>if rank x l p≤m then a p else 0

def scatter (x l : Bool) (a : Mat) : Mat :=
  fun q=>∑p, if move x l p=q then a p else 0

def step (x l : Bool) (m c d e : ℕ) (a : Mat) : Mat :=
  let s := select x l m a
  fun p=>(c*s p+e*(a p-s p))+d*scatter x l s p

theorem select_le (x l : Bool) (m : ℕ) (a : Mat) (p : Idx) :
    select x l m a p≤a p := by unfold select; split <;> omega

def dot {R : Type} [CommSemiring R] (a : Mat) (w : Idx → R) : R :=
  ∑p,(a p:R)*w p

theorem scatter_dot {R : Type} [CommSemiring R] (a : Mat) (x l : Bool) (w : Idx → R) :
    dot (scatter x l a) w = ∑p,(a p:R)*w (move x l p) := by
  simp only [dot,scatter,Nat.cast_sum,sum_mul,Nat.cast_ite,Nat.cast_zero,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem step_dot {R : Type} [CommSemiring R] (a : Mat) (x l : Bool) (m c d e : ℕ)
    (w : Idx → R) :
    dot (step x l m c d e a) w =
      ∑p,(a p:R)*(if rank x l p≤m then c*w p+d*w (move x l p) else e*w p) := by
  have hh := scatter_dot (select x l m a) x l w
  unfold dot at hh ⊢
  simp only [step,Nat.cast_add,Nat.cast_mul,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
  rw [hh]
  simp only [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro p _
  by_cases h : rank x l p≤m <;> simp [select,h] <;> ring

theorem step_mass (a : Mat) (x l : Bool) (m c d e : ℕ) (he : e≤c+d) :
    mass (step x l m c d e a)≤(c+d)*mass a := by
  have h := step_dot a x l m c d e (fun _=>(1:ℕ))
  simp only [dot,Nat.cast_id,mul_one] at h
  unfold mass
  rw [h,mul_sum]
  apply sum_le_sum
  intro p _
  rw [mul_comm]
  apply Nat.mul_le_mul_right
  split <;> omega

theorem word_split (a : Mat) (x l : Bool) (m : ℕ) :
    word (select x l m a)+word (fun p=>a p-select x l m a p)=word a := by
  rw [←word_add]
  apply congrArg word
  funext p
  exact Nat.add_sub_of_le (select_le _ _ _ _ _)

theorem word_step (a : Mat) (x l : Bool) (m c d e : ℕ) :
    word (step x l m c d e a) =
      c*word (select x l m a)+e*(word a-word (select x l m a))+
        d*word (scatter x l (select x l m a)) := by
  unfold step
  rw [word_add,word_add,word_smul,word_smul,word_smul]
  have := word_split a x l m
  rw [add_comm] at this
  rw [Nat.sub_eq_of_eq_add this.symm]

theorem word_select {a : Mat} (ha : ∀i,a i<B) (x l : Bool) {m : ℕ} (hm : m<deg x) :
    word (select x l m a)=
      (word a &&& (if l then prefixMask x (m+1) else suffixMask x (deg x-m))) := by
  cases l
  · rw [if_neg (by decide),←word_suffix x _ (by omega),word_filter ha]
    apply congrArg word
    funext p
    have := axis_lt x p
    simp only [select,rank,Bool.false_eq_true,if_false,show deg x-axis x p≤m ↔ deg x-m≤axis x p by omega]
  · rw [if_pos rfl,←word_prefix x _ (by omega),word_filter ha]
    apply congrArg word
    funext p
    simp [select,rank,Nat.lt_succ_iff]

theorem word_move (a : Mat) (x l : Bool) {m : ℕ} (hm : m<deg x) :
    word (scatter x l (select x l m a)) =
      if l then word (select x l m a) <<< stride x else word (select x l m a) >>> stride x := by
  have h := scatter_dot (select x l m a) x l (fun p=>B^(code p).val)
  simp only [dot,Nat.cast_id] at h
  cases l
  · rw [if_neg (by decide),Nat.shiftRight_eq_div_pow]
    have he : word (select x false m a) =
        word (scatter x false (select x false m a))*2^stride x := by
      unfold word
      rw [h,sum_mul]
      apply sum_congr rfl
      intro p _
      by_cases hp : rank x false p≤m
      · rw [B_eq,←pow_mul,←pow_mul,code_move_right (p:=p) (x:=x) (lt_of_le_of_lt hp hm),pow_add,mul_assoc]
      · simp [select,hp]
    rw [he,Nat.mul_div_cancel _ (by positivity)]
  · rw [if_pos rfl,Nat.shiftLeft_eq]
    unfold word
    rw [h,sum_mul]
    apply sum_congr rfl
    intro p _
    by_cases hp : rank x true p≤m
    · rw [B_eq,←pow_mul,←pow_mul,code_move_left (p:=p) (x:=x) (lt_of_le_of_lt hp hm),pow_add,mul_assoc]
    · simp [select,hp]

#print axioms rank
#print axioms bump
#print axioms move
#print axioms rank_le
#print axioms rank_move
#print axioms move_other
#print axioms code_move_left
#print axioms code_move_right
#print axioms select
#print axioms scatter
#print axioms step
#print axioms select_le
#print axioms dot
#print axioms scatter_dot
#print axioms step_dot
#print axioms step_mass
#print axioms word_split
#print axioms word_step
#print axioms word_select
#print axioms word_move

end KuramotoCore.Round12.SmallSign
