import SmallSignCore

namespace KuramotoCore.Round12.SmallSign
open Finset

abbrev Idx := Fin 41 × Fin 21
abbrev Mat := Idx → ℕ

def code : Idx ≃ Fin 861 :=
  (Equiv.prodComm _ _).trans finProdFinEquiv

theorem code_val (p : Idx) : (code p).val=p.1.val+41*p.2.val := rfl

def word (a : Mat) : ℕ := ∑ p,a p * B^(code p).val
def mass (a : Mat) : ℕ := ∑ p,a p
def digit (w : ℕ) (p : Idx) := w / B^(code p).val % B

theorem B_eq : B=2^K := by rw [B,Nat.shiftLeft_eq,one_mul]
theorem B_pos : 0<B := by rw [B_eq]; positivity

theorem word_add (a b : Mat) :
    word (fun p=>a p+b p)=word a+word b := by
  simp only [word,add_mul,sum_add_distrib]

theorem word_smul (a : Mat) (u : ℕ) :
    word (fun p=>u*a p)=u*word a := by
  simp only [word,mul_assoc,mul_sum]

theorem mass_le (a : Mat) (p : Idx) : a p≤mass a :=
  single_le_sum (f:=a) (fun _ _=>Nat.zero_le _) (mem_univ p)

private def pack {n : ℕ} (f : Fin n → ℕ) := ∑i,f i * B^i.val

private theorem pack_word (a : Mat) :
    word a=pack (fun i=>a (code.symm i)) := by
  unfold pack word
  exact Fintype.sum_equiv code _ _ (fun p=>by simp only [Equiv.symm_apply_apply])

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

theorem word_lt {a : Mat} (ha : ∀ i,a i<B) : word a<B^861 := by
  rw [pack_word]
  exact pack_lt (fun i=>ha _)

theorem digit_word {a : Mat} (ha : ∀ i,a i<B) (p : Idx) :
    digit (word a) p=a p := by
  unfold digit
  rw [pack_word,pack_digit (f:=fun i=>a (code.symm i)) (fun i=>ha _),Equiv.symm_apply_apply]

theorem word_ext {u v : ℕ} (hu : u<B^861) (hv : v<B^861)
    (h : ∀p,digit u p=digit v p) : u=v := by
  suffices T : ∀ (n : ℕ) (u v : ℕ), u<B^n → v<B^n →
      (∀ i : Fin n, u/B^i.val%B=v/B^i.val%B) → u=v from
    T 861 u v hu hv (fun i=>by simpa only [digit,Equiv.apply_symm_apply] using h (code.symm i))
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

#print axioms Idx
#print axioms Mat
#print axioms code
#print axioms code_val
#print axioms word
#print axioms mass
#print axioms digit
#print axioms B_eq
#print axioms B_pos
#print axioms word_add
#print axioms word_smul
#print axioms mass_le
#print axioms word_lt
#print axioms digit_word
#print axioms word_ext

end KuramotoCore.Round12.SmallSign
