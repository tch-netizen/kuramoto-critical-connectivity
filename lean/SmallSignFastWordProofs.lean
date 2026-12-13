import SmallSignFastWord

namespace KuramotoCore.Round12.SmallSign.Fast
open Finset
set_option exponentiation.threshold 512

theorem um_le (a : Vec) (i : U) : a i≤um a :=
  single_le_sum (f:=a) (fun _ _=>Nat.zero_le _) (mem_univ i)

theorem uw_add (a b : Vec) : uw (fun i=>a i+b i)=uw a+uw b := by
  simp only [uw,add_mul,sum_add_distrib]

theorem um_add (a b : Vec) : um (fun i=>a i+b i)=um a+um b := by
  simp only [um,sum_add_distrib]

/- The same positional identities as in SmallSignWord, now for an individual
   degree-twenty factor and a 90-bit outward shift. -/
private def pack {n : ℕ} (f : Fin n → ℕ) := ∑i,f i * B^i.val

private theorem pack_succ {n : ℕ} (f : Fin (n+1) → ℕ) :
    pack f=f 0+B*pack (fun i=>f i.succ) := by
  unfold pack
  rw [Fin.sum_univ_succ,mul_sum]
  simp only [Fin.val_zero,Fin.val_succ,pow_zero,mul_one,pow_succ',mul_left_comm]

private theorem pack_lt {n : ℕ} {f : Fin n → ℕ} (hf : ∀ i,f i<B) :
    pack f<B^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have hs := Nat.mul_le_mul_left B (Nat.succ_le_of_lt (ih (f:=fun i=>f i.succ) (fun i=>hf _)))
    rw [pack_succ,pow_succ']
    rw [Nat.mul_succ] at hs
    have hp := hf 0
    omega

private theorem pack_digit {n : ℕ} {f : Fin n → ℕ} (hf : ∀ i,f i<B) (j : Fin n) :
    pack f/B^j.val%B=f j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [pack_succ]
    refine Fin.cases ?_ (fun i=>?_) j
    · rw [Fin.val_zero,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hf _)]
    · rw [Fin.val_succ,pow_succ',←Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ B_pos,Nat.div_eq_of_lt (hf _),zero_add]
      exact ih (f:=fun k=>f k.succ) (fun k=>hf _) i


private theorem uw_ext {u v : ℕ} (hu : u<B^21) (hv : v<B^21)
    (h : ∀p : U,u/B^p.val%B=v/B^p.val%B) : u=v := by
  suffices T : ∀ (n : ℕ) (u v : ℕ), u<B^n → v<B^n →
      (∀ i : Fin n, u/B^i.val%B=v/B^i.val%B) → u=v from
    T 21 u v hu hv h
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro u v hu hv ht
    have he := ht 0
    simp only [Fin.val_zero,pow_zero,Nat.div_one] at he
    rw [pow_succ] at hu hv
    have hd := ih (u/B) (v/B) ((Nat.div_lt_iff_lt_mul B_pos).mpr hu)
      ((Nat.div_lt_iff_lt_mul B_pos).mpr hv) (fun i=>by
        simpa only [Fin.val_succ,pow_succ',Nat.div_div_eq_div_mul] using ht i.succ)
    simpa only [hd,he,Nat.mod_add_div] using (Nat.mod_add_div u B).symm


private theorem geo (d n : ℕ) :
    low d * (∑i : Fin n,(2^d)^i.val)=low (d*n) := by
  induction n with
  | zero => simp [low_eq]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc,mul_add]
    simp only [Fin.coe_castSucc,Fin.val_last,ih]
    apply Nat.add_right_cancel (m:=1)
    rw [low_add,Nat.mul_succ,pow_add,←pow_mul,←low_add (d*n),←low_add d]
    ring

private theorem rep (d n : ℕ) (hd : 0<d) :
    repeatBlock d n = ∑ i : Fin n,(2^d)^i.val := by
  have hp : 0<low d := by rw [low_eq]; exact Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hd.ne')
  rw [repeatBlock,←geo,Nat.mul_div_cancel_left _ hp]


theorem uw_const (n : ℕ) : uw (fun _=>n)=smallUnits*n := by
  rw [uw,smallUnits,rep _ _ (by decide),←mul_sum,B_eq,mul_comm]

private def digit21 (w : ℕ) (p : U) := w/B^p.val%B

private theorem digit21_uw {a : Vec} (ha : ∀i,a i<B) (p : U) :
    digit21 (uw a) p=a p := pack_digit ha p

private theorem digit21_and (u v : ℕ) (p : U) :
    digit21 (u &&& v) p=(digit21 u p &&& digit21 v p) := by
  simp only [digit21,B_eq,←pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]

private theorem digit21_shr (d w : ℕ) (hd : d≤K) (i : U) :
    (digit21 (w >>> d) i &&& low (K-d))=digit21 w i/2^d := by
  rw [low_eq,Nat.and_two_pow_sub_one_eq_mod,digit21,digit21,Nat.shiftRight_eq_div_pow]
  rw [Nat.div_div_eq_div_mul,mul_comm,←Nat.div_div_eq_div_mul]
  have hh : B=2^d * 2^(K-d) := by rw [B_eq,←pow_add,Nat.add_sub_of_le hd]
  rw [Nat.mod_mod_of_dvd _ (show 2^(K-d)∣B from ⟨2^d,by rwa [mul_comm]⟩)]
  rw [show ∀ x,x%B/2^d=x/2^d%2^(K-d) from fun x=>by rw [hh,Nat.mod_mul_right_div_self]]


theorem uw_round {a : Vec} (ha : um a≤2^399) (b : Bool) :
    rounded b (uw a)=uw (fun i=>rd 90 b (a i)) := by
  let t := fun i=>a i+carry 90 b
  have hu : low (K-90)<B := by decide +kernel
  have ht (i : U) : t i<B := by
    have hm : carry 90 b≤2^90 := by cases b <;> decide +kernel
    exact lt_of_le_of_lt (Nat.add_le_add ((um_le a i).trans ha) hm) (by decide +kernel)
  have hr (i : U) : rd 90 b (a i)<B := lt_of_le_of_lt (Nat.div_le_self _ _) (ht i)
  have he : (if b then uw a+smallUnits*low 90 else uw a)=uw t := by
    unfold t
    rw [uw_add,uw_const]
    cases b <;> simp [carry]
  unfold rounded
  rw [he,←uw_const]
  apply uw_ext _ (pack_lt hr)
  · intro p
    change digit21 _ p=digit21 (uw _) p
    rw [digit21_and,digit21_uw (fun _=>hu),digit21_uw hr,digit21_shr 90 _ (by decide),
      digit21_uw ht]
    rfl
  · have hh := pack_lt (fun _ : U=>hu)
    rw [B_eq,←pow_mul] at hh ⊢
    exact Nat.and_lt_two_pow _ hh

private theorem expand_aux (x w n : ℕ) :
    expandAux x w n=∑i : Fin n,w/B^i.val%B*x^i.val := by
  induction n with
  | zero => simp [expandAux]
  | succ n ih =>
    rw [expandAux,ih,Fin.sum_univ_castSucc]
    rfl

theorem uw_expand {a : Vec} (ha : um a<B) (x : ℕ) :
    expand x (uw a)=∑i,a i*x^i.val := by
  unfold expand
  split
  · subst x
    rfl
  · rw [expand_aux]
    apply sum_congr rfl
    intro i _
    exact congrArg (· * x^i.val) (pack_digit (fun k=>(um_le a k).trans_lt ha) i)

#print axioms um_le
#print axioms uw_add
#print axioms um_add
#print axioms uw_const
#print axioms uw_round
#print axioms uw_expand

end KuramotoCore.Round12.SmallSign.Fast
