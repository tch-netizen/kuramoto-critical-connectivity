import SmallSignFastValid

namespace KuramotoCore.Round12.SmallSign
namespace Fast
open Finset
noncomputable section

theorem one_valid : Valid (exactBase 0 1) (fun _=>1) := by
  simpa using exactBase_valid 0 1

theorem arg_valid : Valid arg (fun x=>20711/50000*x) := by
  apply ((scalar_valid width).mul (exactBase_valid 1 1)).congr
  intros
  norm_num [width]

theorem qp_valid : Valid qp denP := by
  apply (one_valid.add (arg_valid.pow 2).neg).congr
  intros
  simp only [denP,sub_eq_add_neg]

theorem qq_valid : Valid qq denQ :=
  one_valid.add (arg_valid.pow 2)

theorem qg_valid : Valid qg denG := by
  apply (qp_valid.add ((exactBase_valid 0 8).mul arg_valid)).congr
  intros
  norm_num [denP,denG]
  ring

variable {a b : Blk} {f g : ℝ→ℝ}

theorem Valid.pad (ha : Valid a f) (hb : Valid b g) (n : ℕ) :
    Valid (Fast.pad a b n) (fun x=>f x*g x^n) := by
  unfold Fast.pad
  split
  · subst n; simpa using ha
  · exact ha.mul (hb.pow n)

def Frac.Good (e : Frac) (f : ℝ→ℝ) :=
  Valid e.num (fun x=>e.den x*f x)

variable {e t : Frac}

theorem Frac.Good.more (he : e.Good f) {p q g : ℕ}
    (hp : e.p≤p) (hq : e.q≤q) (hg : e.g≤g) :
    Valid (e.more p q g) (fun x=>denP x^p*denQ x^q*denG x^g*f x) := by
  unfold Good at he
  apply (((he.pad qp_valid _).pad qq_valid _).pad qg_valid _).congr
  intro x _ _
  dsimp only [Frac.den]
  conv_rhs =>
    rw [←Nat.add_sub_of_le hp,←Nat.add_sub_of_le hq,←Nat.add_sub_of_le hg,
      pow_add,pow_add,pow_add]
  ring

theorem Frac.Good.add (he : e.Good f) (ht : t.Good g) : (e.add t).Good (fun x=>f x+g x) := by
  apply ((he.more (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)).add
    (ht.more (le_max_right _ _) (le_max_right _ _) (le_max_right _ _))).congr
  intro x _ _
  simp only [Frac.add,Frac.den,mul_add]

theorem Frac.Good.neg (he : e.Good f) : e.neg.Good (fun x=>-f x) := by
  unfold Good at *
  apply he.neg.congr
  intro x _ _
  simp only [Frac.neg,Frac.den,mul_neg]

theorem Frac.Good.mul (he : e.Good f) (ht : t.Good g) : (e.mul t).Good (fun x=>f x*g x) := by
  unfold Good at *
  apply (he.mul ht).congr
  intro x _ _
  simp only [Frac.mul,Frac.den,pow_add]
  ring

theorem Frac.Good.pow (he : e.Good f) (n : ℕ) : (e.pow n).Good (fun x=>f x^n) := by
  unfold Good at *
  apply (he.pow n).congr
  intro x _ _
  simp only [Frac.pow,Frac.den,pow_mul,mul_pow]

theorem compile_valid (p : Poly Coeff) :
    (compile p).Good (fun x=>p.eval Coeff.val x) := by
  induction p with
  | add _ _ he ht => exact he.add ht
  | sub _ _ he ht =>
    simp only [Poly.eval,sub_eq_add_neg]
    exact he.add ht.neg
  | mul _ _ he ht => exact he.mul ht
  | neg _ he => exact he.neg
  | pow _ n he => exact he.pow n
  | invP | invQ | invG =>
    apply one_valid.congr
    intro x hx hx'
    obtain ⟨hp,hq,hg⟩ := den_pos hx hx'
    simp [compile,Poly.eval,Frac.den,hp.ne',hq.ne',hg.ne']
  | num n => simpa [compile,Poly.eval,Frac.Good,Frac.den] using exactBase_valid 0 n
  | var => simpa [compile,Poly.eval,Frac.Good,Frac.den] using exactBase_valid 1 1
  | ofScalar u => simpa [compile,Poly.eval,Frac.Good,Frac.den] using scalar_valid u

theorem clear_valid {p : Poly Coeff} (h : fits p) :
    Valid (clear p) (fun x=>total x*p.eval Coeff.val x) := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at h
  simpa only [clear,total,pow_one] using
    (compile_valid p).more h.1.1.1 h.1.1.2 h.1.2

theorem clear_ok {p : Poly Coeff} (h : fits p) : (clear p).ok := by
  simp only [fits,Bool.and_eq_true] at h
  exact h.2

end

#print axioms one_valid
#print axioms arg_valid
#print axioms qp_valid
#print axioms qq_valid
#print axioms qg_valid
#print axioms Valid.pad
#print axioms Frac.Good
#print axioms Frac.Good.more
#print axioms Frac.Good.add
#print axioms Frac.Good.neg
#print axioms Frac.Good.mul
#print axioms Frac.Good.pow
#print axioms compile_valid
#print axioms clear_valid
#print axioms clear_ok

end Fast
end KuramotoCore.Round12.SmallSign
