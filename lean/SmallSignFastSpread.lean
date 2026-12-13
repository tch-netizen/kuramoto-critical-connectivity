import SmallSignFastWordProofs

namespace KuramotoCore.Round12.SmallSign.Fast
open Finset
set_option exponentiation.threshold 512

def spread (x w : ℕ) :=
  if x=B then w
  else if x=B^41 then (w*repeatBlock (40*K) 21) &&& (repeatBlock (41*K) 21*low K)
  else if x=B^42 then (w*repeatBlock (41*K) 21) &&& (repeatBlock (42*K) 21*low K)
  else expand x w

private theorem geom (d n : ℕ) :
    low d * (∑i : Fin n,(2^d)^i.val)=low (d*n) := by
  induction n with
  | zero => simp [low_eq]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc,mul_add]
    simp only [Fin.coe_castSucc,Fin.val_last,ih]
    apply Nat.add_right_cancel (m:=1)
    rw [low_add,Nat.mul_succ,pow_add,←pow_mul,←low_add (d*n),←low_add d]
    ring

private theorem reps (d : ℕ) (hd : 0<d) :
    repeatBlock (d*K) 21 = ∑i : U,(B^d)^i.val := by
  have hs : 0<d*K := Nat.mul_pos hd (by decide)
  have hp : 0<low (d*K) := by
    rw [low_eq]
    exact Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hs.ne')
  rw [repeatBlock,←geom,Nat.mul_div_cancel_left _ hp,B_eq,←pow_mul,mul_comm K d]

section

variable (d : ℕ) (hd : d=40 ∨ d=41)

private def place (d : ℕ) (hd : d=40 ∨ d=41) (p : Cell) : Idx :=
  code.symm ⟨p.1.val+d*p.2.val,by rcases hd with rfl|rfl <;> omega⟩

private theorem place_idx (p : Cell) :
    (code (place d hd p)).val=p.1.val+d*p.2.val := by
  rw [place,Equiv.apply_symm_apply]

private theorem place_inj : Function.Injective (place d hd) := by
  intro p q he
  have h := congrArg (fun x=>(code x).val) he
  simp only [place_idx] at h
  rcases hd with rfl|rfl <;> apply Prod.ext <;> apply Fin.ext <;> omega

private def entries (d : ℕ) (hd : d=40 ∨ d=41) (f : Cell → ℕ) : Mat := fun z=>
  ∑p,if place d hd p=z then f p else 0

private theorem entries_here (f : Cell → ℕ) (p : Cell) :
    entries d hd f (place d hd p)=f p := by
  simp [entries,(place_inj d hd).eq_iff]

private theorem entries_away (f : Cell → ℕ) {z : Idx} (h : ¬∃p,place d hd p=z) :
    entries d hd f z=0 := by
  push_neg at h
  simp [entries,h]

private theorem entries_lt (f : Cell → ℕ) (hf : ∀p,f p<B) (z : Idx) :
    entries d hd f z<B := by
  by_cases h : ∃p,place d hd p=z
  · obtain ⟨p,rfl⟩ := h
    rw [entries_here]
    exact hf p
  · rw [entries_away _ _ _ h]
    exact B_pos

private theorem entries_word (f : Cell → ℕ) :
    word (entries d hd f)=∑p,f p*B^(p.1.val+d*p.2.val) := by
  simp only [word,entries,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp [place_idx]

private theorem uniform_word (a : Vec) :
    word (entries d hd (fun p=>a p.1))=uw a*repeatBlock (d*K) 21 := by
  rw [entries_word,Fintype.sum_prod_type,reps d (by omega),uw,sum_mul]
  simp only [mul_sum,pow_add,pow_mul,mul_assoc]

private theorem diagonal_word (a : Vec) :
    word (entries d hd (fun p=>if p.1=p.2 then a p.1 else 0))=
      ∑i,a i*(B^(d+1))^i.val := by
  rw [entries_word,Fintype.sum_prod_type]
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
  apply sum_congr rfl
  intro i _
  rw [←pow_mul,add_mul,one_mul,add_comm i.val]

include hd in
private theorem spread_mask (a : Vec) (ha : um a<B) :
    ((uw a*repeatBlock (d*K) 21) &&& (repeatBlock ((d+1)*K) 21*low K))=
      ∑i,a i*(B^(d+1))^i.val := by
  have hm : repeatBlock ((d+1)*K) 21*low K=
      word (entries d hd (fun p=>if p.1=p.2 then low K else 0)) := by
    rw [diagonal_word d hd (fun _=>low K),reps (d+1) (by omega),←mul_sum,mul_comm]
  have hl (p : Cell) : a p.1<B := (um_le a _).trans_lt ha
  have hr (p : Cell) : (if p.1=p.2 then low K else 0)<B := by
    split
    · rw [B_eq,←low_add]
      omega
    · exact B_pos
  rw [←uniform_word d hd,hm,word_and (entries_lt d hd _ hl) (entries_lt d hd _ hr),
    ←diagonal_word d hd]
  apply congrArg word
  funext z
  by_cases h : ∃p,place d hd p=z
  · obtain ⟨p,rfl⟩ := h
    simp only [entries_here]
    split
    · rw [low_eq,Nat.and_two_pow_sub_one_of_lt_two_pow (show a p.1<2^K from hl p)]
    · simp
  · simp [entries_away d hd _ h]

end

theorem spread_eq (a : Vec) (h : um a<B) (x : ℕ) :
    spread x (uw a)=∑i,a i*x^i.val := by
  unfold spread
  split
  · subst x
    rfl
  split
  · subst x
    exact spread_mask 40 (Or.inl rfl) a h
  split
  · subst x
    exact spread_mask 41 (Or.inr rfl) a h
  · exact uw_expand h x

#print axioms spread
#print axioms spread_eq

end KuramotoCore.Round12.SmallSign.Fast
