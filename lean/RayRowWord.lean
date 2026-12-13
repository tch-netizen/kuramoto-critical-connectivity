import RayRowPacked

namespace KuramotoCore.Round12.Rays.RowCheck
open RaySign

def zword (f : Idx → ℤ) : ℤ :=
  ∑p,(B:ℤ)^(code p).val*f p

theorem zword_add (f g : Idx → ℤ) :
    zword (fun i=>f i+g i)=zword f+zword g := by
  simp only [zword,mul_add,Finset.sum_add_distrib]

theorem zword_nat (f : Mat) : zword (fun i=>(f i:ℤ))=word f := by
  unfold zword word
  push_cast
  apply Finset.sum_congr rfl
  exact fun _ _=>mul_comm _ _

theorem zword_nonneg (f : Idx → ℤ) (hb : ∀i,|f i|≤2^220)
    (h : test (zword f)=true) (p : Idx) : 0≤f p := by
  let c := 2^(K-1)
  have hc : c<B := by decide +kernel
  have hh : (2:ℤ)^220<c := by decide +kernel
  have h₁ : c+c=B := by decide +kernel
  have hs : signBit=word (fun _=>c) := by rw [signBit,Nat.shiftLeft_eq,word_const]
  let d := fun i=>(f i+c).toNat
  have hd (i : Idx) : d i<B := by
    unfold d
    have := (abs_le.mp (hb i)).2
    omega
  have he : (zword f+signBit).toNat=word d := by
    rw [hs,←zword_nat,←zword_add]
    have hf : (fun i=>f i+c)=(fun i=>(d i:ℤ)) := by
      funext i
      unfold d
      have := (abs_le.mp (hb i)).1
      omega
    rw [hf,zword_nat,Int.toNat_natCast]
  unfold test at h
  rw [beq_iff_eq,he,hs] at h
  have ht := congrArg (fun u=>digit u p) h
  simp only [digit_and,digit_word hd,digit_word (fun _=>hc)] at ht
  have hbit : (d p).testBit (K-1)=true := by
    simpa only [Nat.testBit_and,c,Nat.testBit_two_pow_self,Bool.and_true] using
      congrArg (fun u=>u.testBit (K-1)) ht
  have hl : c≤(f p+c).toNat := Nat.testBit_implies_ge hbit
  omega

end KuramotoCore.Round12.Rays.RowCheck

#print axioms KuramotoCore.Round12.Rays.RowCheck.zword_nonneg
