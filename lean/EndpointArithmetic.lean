import ExplicitCandidate
import Mathlib.Data.ZMod.Basic

namespace KuramotoCore.S7Explicit

def evenPart {R : Type} [CommSemiring R] (a b : R) : R :=
  312976*a^8 + 2547752*a^6*b^2 + 3260545*a^4*b^4 + 724012*a^2*b^6 + 13636*b^8

def oddPart {R : Type} [CommSemiring R] (a b : R) : R :=
  1211776*a^7*b + 3537088*a^5*b^3 + 1949592*a^3*b^5 + 151504*a*b^7

theorem mu0_homogeneous (t : ℝ) : evenPart (mu0*t) t = oddPart (mu0*t) t := by
  have hq := canonicalQ_spec
  let q := canonicalQ
  let s := t/(7+q)
  have ht : t=(7+q)*s :=
    (mul_div_cancel₀ t (ne_of_gt (by dsimp [q]; linarith only [hq.1] : 0<7+q))).symm
  have hm : mu0*t=(4+2*q)*s := by
    change ((4+2*q)/(7+q))*t=(4+2*q)*(t/(7+q))
    ring
  have he : evenPart ((4+2*q)*s) ((7+q)*s)-oddPart ((4+2*q)*s) ((7+q)*s)=
      1562500*s^8*S7Algebra.polynomial q := by
    unfold evenPart oddPart S7Algebra.polynomial
    ring
  rw [hm,ht]
  apply sub_eq_zero.mp
  exact he.trans (by rw [show S7Algebra.polynomial q=0 from hq.2.2, mul_zero])

theorem mod_eleven_descent : ∀a b : ZMod 11,
    evenPart a b = oddPart a b → a=0 ∧ b=0 := by
  decide +kernel

theorem endpoint_no_natural_ratio (b : ℕ) (hb : 0<b) (a : ℕ) :
    mu0*(b:ℝ) ≠ (a:ℝ) := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    intro h
    have he := mu0_homogeneous (b:ℝ)
    rw [h] at he
    have hn : evenPart a b = oddPart a b := by
      unfold evenPart oddPart at he ⊢
      exact_mod_cast he
    have hz : evenPart (a:ZMod 11) (b:ZMod 11) = oddPart (a:ZMod 11) (b:ZMod 11) := by
      have heq := congrArg (fun t : ℕ => (t : ZMod 11)) hn
      simpa only [evenPart,oddPart,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using heq
    obtain ⟨ha,hb'⟩ := mod_eleven_descent _ _ hz
    obtain ⟨x,hx⟩ := (ZMod.natCast_zmod_eq_zero_iff_dvd a 11).mp ha
    obtain ⟨y,hy⟩ := (ZMod.natCast_zmod_eq_zero_iff_dvd b 11).mp hb'
    apply ih y (by omega) (by omega) x
    rw [hx,hy,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at h
    linarith only [h]

end KuramotoCore.S7Explicit

#print axioms KuramotoCore.S7Explicit.mu0_homogeneous
#print axioms KuramotoCore.S7Explicit.mod_eleven_descent
#print axioms KuramotoCore.S7Explicit.endpoint_no_natural_ratio
