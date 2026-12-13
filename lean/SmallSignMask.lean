import SmallSignWord

namespace KuramotoCore.Round12.SmallSign
open Finset
set_option exponentiation.threshold 512

def axis (x : Bool) (p : Idx) : ℕ := if x then p.1.val else p.2.val

theorem axis_lt (x : Bool) (p : Idx) : axis x p<deg x+1 := by
  cases x
  · exact p.2.isLt
  · exact p.1.isLt

theorem low_eq (d : ℕ) : low d=2^d-1 := by rw [low,Nat.shiftLeft_eq,one_mul]
theorem low_add (d : ℕ) : low d+1=2^d := by rw [low_eq,Nat.sub_add_cancel (show 1≤2^d from Nat.succ_le_of_lt (by positivity))]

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

private theorem geo_prefix (d m : ℕ) {n : ℕ} (hm : m≤n) :
    (∑i : Fin n,(if i.val<m then low d else 0)*(2^d)^i.val)=low (d*m) := by
  induction m with
  | zero => simp [low_eq]
  | succ m ih =>
    have he (i : Fin n) : (if i.val<m+1 then low d else 0)*(2^d)^i.val=
        (if i.val<m then low d else 0)*(2^d)^i.val+
        (if (⟨m,hm⟩ : Fin n)=i then low d*(2^d)^m else 0) := by
      by_cases h : (⟨m,hm⟩ : Fin n)=i
      · subst i
        simp
      · have h' : i.val≠m := by intro e; exact h (Fin.ext e.symm)
        simp only [if_neg h,add_zero,show i.val<m+1 ↔ i.val<m by omega]
    simp only [he,sum_add_distrib,ih (by omega),sum_ite_eq,mem_univ,if_true]
    have h := geo d (m+1)
    rw [Fin.sum_univ_castSucc,mul_add] at h
    simpa only [Fin.coe_castSucc,Fin.val_last,geo] using h

private theorem rep (d n : ℕ) (hd : 0<d) :
    repeatBlock d n = ∑ i : Fin n,(2^d)^i.val := by
  have hp : 0<low d := by rw [low_eq]; exact Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hd.ne')
  rw [repeatBlock,←geo,Nat.mul_div_cancel_left _ hp]

theorem word_const (n : ℕ) : word (fun _=>n)=units*n := by
  have h : word (fun _=>n)=∑ i : Fin 861, n*B^i.val :=
    Fintype.sum_equiv code _ _ (fun _=>rfl)
  rw [h,units,rep _ _ (by decide),←mul_sum,B_eq,mul_comm]

theorem word_prefix (x : Bool) (m : ℕ) (hm : m≤deg x+1) :
    word (fun p=>if axis x p<m then low K else 0)=prefixMask x m := by
  unfold word
  rw [Fintype.sum_prod_type]
  cases x <;> norm_num [deg] at hm
  · simp only [axis,Bool.false_eq_true,if_false,code_val,pow_add,pow_mul,B_eq]
    rw [sum_comm]
    calc
      _ = ∑j : Fin 21, (if j.val<m then low (K*41) else 0)*(2^(K*41))^j.val := by
        apply sum_congr rfl
        intro j _
        by_cases hj : j.val<m
        · simp only [hj,if_true,←mul_assoc,←sum_mul,←mul_sum,geo,pow_mul]
        · simp only [hj,if_false,zero_mul,sum_const_zero]
      _ = _ := by rw [geo_prefix _ _ hm,prefixMask,if_neg (by decide),show 41*K=K*41 by ring]
  · simp only [axis,if_true,code_val,pow_add,pow_mul,B_eq]
    simp only [←mul_assoc,←mul_sum,←sum_mul,geo_prefix _ _ hm]
    rw [prefixMask,if_pos rfl,rep _ _ (by decide),show 41*K=K*41 by ring,pow_mul]

theorem all_low : units * low K=low (K*861) := by
  rw [units,rep _ _ (by decide),mul_comm,geo]

theorem word_suffix (x : Bool) (m : ℕ) (hm : m≤deg x+1) :
    word (fun p=>if m≤axis x p then low K else 0)=suffixMask x m := by
  have h : (fun p=> (if m≤axis x p then low K else 0)+(if axis x p<m then low K else 0)) =
      (fun _ : Idx=>low K) := by
    funext i
    rcases le_or_gt m (axis x i) with h|h
    · simp [h,not_lt.mpr h]
    · simp [h,not_le.mpr h]
  have ht := congrArg word h
  rw [word_add,word_prefix _ _ hm,word_const,all_low] at ht
  exact (Nat.eq_sub_of_add_eq ht)

theorem digit_and (u v : ℕ) (p : Idx) :
    digit (u &&& v) p=(digit u p &&& digit v p) := by
  simp only [digit,B_eq,←pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]

theorem word_and {a b : Mat} (ha : ∀ p,a p<B) (hb : ∀ p,b p<B) :
    (word a &&& word b)=word (fun i=>a i &&& b i) := by
  have h (p : Idx) : (a p &&& b p)<B := by
    rw [B_eq] at hb ⊢
    exact Nat.and_lt_two_pow _ (hb p)
  have hu : (word a &&& word b)<B^861 := by
    have hh := word_lt hb
    rw [B_eq,←pow_mul] at hh ⊢
    exact Nat.and_lt_two_pow _ hh
  apply word_ext hu (word_lt h)
  intro p
  rw [digit_and,digit_word ha,digit_word hb,digit_word h]

theorem word_filter {a : Mat} (ha : ∀p,a p<B) (P : Idx → Prop) [DecidablePred P] :
    (word a &&& word (fun i=>if P i then low K else 0))=
      word (fun i=>if P i then a i else 0) := by
  have h : low K<B := by rw [B_eq,←low_add]; omega
  rw [word_and ha (by intro p; split; exact h; exact B_pos)]
  congr 1
  funext p
  by_cases hp : P p
  · simp only [if_pos hp,low_eq,Nat.and_two_pow_sub_one_of_lt_two_pow (show a p<2^K from ha p)]
  · simp [hp]

#print axioms axis
#print axioms axis_lt
#print axioms low_eq
#print axioms low_add
#print axioms word_const
#print axioms word_prefix
#print axioms all_low
#print axioms word_suffix
#print axioms digit_and
#print axioms word_and
#print axioms word_filter

end KuramotoCore.Round12.SmallSign
