import SmallSignMask

namespace KuramotoCore.Round12.SmallSign
open Finset
set_option exponentiation.threshold 512

theorem guard_digits {a : Mat} (ha : ∀i,a i<B) (hg : guard (word a)) :
    ∀ i, a i<2^320 := by
  have h : low 80 <<< (K-80)<B := by decide +kernel
  unfold guard at hg
  rw [beq_iff_eq,Nat.shiftLeft_eq,mul_assoc,←Nat.shiftLeft_eq,←word_const] at hg
  intro i
  have he := congrArg (fun u=>digit u i) hg
  simp only [digit_and,digit_word ha,digit_word (fun _=>h)] at he
  have hh : (a i &&& (low 80 <<< (K-80)))=0 := by simpa only [show digit 0 i=0 by simp [digit]] using he
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  by_cases h' : j<K
  · have hm : (low 80 <<< (K-80)).testBit j=true := by
      rw [Nat.testBit_shiftLeft,low_eq,Nat.testBit_two_pow_sub_one]
      have hx : K=400 := rfl
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      omega
    simpa only [Nat.testBit_and,hm,Bool.and_true,Nat.zero_testBit] using
      congrArg (fun u=>u.testBit j) hh
  · apply Nat.testBit_lt_two_pow
    rw [B_eq] at ha
    exact lt_of_lt_of_le (ha i) (Nat.pow_le_pow_right (by decide) (le_of_not_gt h'))

theorem guard_mass {a : Mat} (ha : ∀i,a i<B) (hg : guard (word a)) :
    mass a<2^330 := by
  have h := guard_digits ha hg
  have hc : (∑_ : Idx,(2:ℕ)^320)<2^330 := by
    rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul]
    decide +kernel
  exact lt_of_le_of_lt (sum_le_sum (fun i _=>(h i).le)) hc

theorem signs {a b : Mat} (ha : ∀i,a i<B) (hb : ∀i,b i<B)
    (ga : guard (word a)) (gb : guard (word b)) (h : sign (word a) (word b)) :
    ∀i,b i≤a i := by
  have ua := guard_digits ha ga
  have ub := guard_digits hb gb
  let c := 2^(K-1)
  have hc : c<B := by decide +kernel
  have h₀ : 2^320≤c := by decide +kernel
  have h₁ : c+c=B := by decide +kernel
  have hs : signBit=word (fun _=>c) := by rw [signBit,Nat.shiftLeft_eq,word_const]
  let d := fun i=>a i+c-b i
  have hd (i : Idx) : d i<B := by unfold d; have := ua i; omega
  have he : word a+signBit-word b=word d := by
    apply Nat.sub_eq_of_eq_add
    rw [hs,←word_add,←word_add]
    apply congrArg word
    funext i
    unfold d
    have := ub i
    omega
  intro i
  unfold sign at h
  rw [beq_iff_eq,he,hs] at h
  have ht := congrArg (fun u=>digit u i) h
  simp only [digit_and,digit_word hd,digit_word (fun _=>hc)] at ht
  have hbit : (d i).testBit (K-1)=true := by
    simpa only [Nat.testBit_and,c,Nat.testBit_two_pow_self,Bool.and_true] using
      congrArg (fun u=>u.testBit (K-1)) ht
  have he' : c≤a i+c-b i := Nat.testBit_implies_ge hbit
  have := ub i
  omega

def carry (d : ℕ) (neg : Bool) := if neg then low d else 0
def rd (d : ℕ) (neg : Bool) (v : ℕ) := (v+carry d neg)/2^d

private theorem digit_shr (d w : ℕ) (hd : d≤K) (i : Idx) :
    (digit (w >>> d) i &&& low (K-d))=digit w i/2^d := by
  rw [low_eq,Nat.and_two_pow_sub_one_eq_mod,digit,digit,Nat.shiftRight_eq_div_pow]
  rw [Nat.div_div_eq_div_mul,mul_comm,←Nat.div_div_eq_div_mul]
  have hh : B=2^d * 2^(K-d) := by rw [B_eq,←pow_add,Nat.add_sub_of_le hd]
  rw [Nat.mod_mod_of_dvd _ (show 2^(K-d)∣B from ⟨2^d,by rwa [mul_comm]⟩)]
  rw [show ∀ x,x%B/2^d=x/2^d%2^(K-d) from fun x=>by rw [hh,Nat.mod_mul_right_div_self]]

theorem word_shrink {d : ℕ} (neg : Bool) (hd : d≤40)
    {a : Mat} (ha : ∀i,a i≤2^399) :
    shrink d neg (word a)=word (fun i=>rd d neg (a i)) := by
  let t := fun i=>a i+carry d neg
  have hd' : d≤K := le_trans hd (by decide)
  have hu : low (K-d)<B := by
    rw [B_eq,low_eq]
    have hp : 2^(K-d)≤2^K := Nat.pow_le_pow_right (by decide) (Nat.sub_le K d)
    have hq : 0<2^K := by positivity
    omega
  have ht (i : Idx) : t i<B := by
    have hm : carry d neg≤2^40 := by
      unfold carry
      split
      · rw [low_eq]
        exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) hd)
      · exact Nat.zero_le _
    exact lt_of_le_of_lt (Nat.add_le_add (ha i) hm) (by decide +kernel)
  have hr (i : Idx) : rd d neg (a i)<B := lt_of_le_of_lt (Nat.div_le_self _ _) (ht i)
  have he : (if neg then word a+units*low d else word a)=word t := by
    unfold t
    rw [word_add,word_const]
    cases neg <;> simp [carry]
  unfold shrink
  rw [he,←word_const]
  apply word_ext _ (word_lt hr)
  · intro p
    rw [digit_and,digit_word (fun _=>hu),digit_word hr,digit_shr d _ hd',digit_word ht]
    rfl
  · have hh := word_lt (fun _ : Idx=>hu)
    rw [B_eq,←pow_mul] at hh ⊢
    exact Nat.and_lt_two_pow _ hh

#print axioms guard_digits
#print axioms guard_mass
#print axioms signs
#print axioms carry
#print axioms rd
#print axioms word_shrink

end KuramotoCore.Round12.SmallSign
