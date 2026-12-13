import SmallSignCompile

namespace KuramotoCore.Round12.SmallSign

def Frac.Good (f : Frac) (x u : ℝ) : Prop :=
  cv x f.num=f.den x*u

variable {x u v : ℝ} {f h : Frac}

theorem Frac.Good.more (hf : f.Good x u) {p q g : ℕ} (hp : f.p≤p) (hq : f.q≤q) (hg : f.g≤g) :
    cv x (f.more p q g)=denP x^p*denQ x^q*denG x^g*u := by
  unfold Good at hf
  simp only [Frac.more,cv_more,cv_p,cv_q,cv_g,hf,Frac.den]
  conv_rhs => rw [←Nat.add_sub_of_le hp,←Nat.add_sub_of_le hq,←Nat.add_sub_of_le hg,
    pow_add,pow_add,pow_add]
  ring

theorem Frac.Good.add (hf : f.Good x u) (hh : h.Good x v) : (f.add h).Good x (u+v) := by
  simp only [Good,Frac.add,cv_add,Frac.den,hf.more (le_max_left _ _) (le_max_left _ _) (le_max_left _ _),
    hh.more (le_max_right _ _) (le_max_right _ _) (le_max_right _ _),mul_add]

theorem Frac.Good.neg (hf : f.Good x u) : f.neg.Good x (-u) := by
  change cv x (csNeg f.num)=f.den x*(-u)
  unfold Good at hf
  rw [cv_neg,hf,mul_neg]

theorem Frac.Good.mul (hf : f.Good x u) (hh : h.Good x v) : (f.mul h).Good x (u*v) := by
  unfold Good at *
  simp only [Frac.mul,cv_times,hf,hh,Frac.den,pow_add]
  ring

theorem Frac.Good.pow (hf : f.Good x u) (n : ℕ) : (f.pow n).Good x (u^n) := by
  unfold Good at *
  simp only [Frac.pow,cv_power,hf,Frac.den,mul_pow,pow_mul]

theorem den_pos (hx : 0≤x) (hx' : x≤1) : 0<denP x ∧ 0<denQ x ∧ 0<denG x := by
  have hp : 0<denP x := by
    unfold denP
    nlinarith only [mul_nonneg hx (sub_nonneg.mpr hx'),hx']
  refine ⟨hp,by unfold denQ; positivity,?_⟩
  unfold denP at hp
  unfold denG
  linarith only [hx,hp]

theorem compile_good (hx : 0≤x) (hx' : x≤1) (p : Poly Coeff) :
    (compile p).Good x (p.eval Coeff.val x) := by
  obtain ⟨hp,hq,hg⟩ := den_pos hx hx'
  induction p with
  | add _ _ hf hh => exact hf.add hh
  | sub _ _ hf hh =>
    simp only [Poly.eval,sub_eq_add_neg]
    exact hf.add hh.neg
  | mul _ _ hf hh => exact hf.mul hh
  | neg _ hf => exact hf.neg
  | pow _ n hf => exact hf.pow n
  | invP => simp [compile,Poly.eval,Frac.Good,Frac.den,cv,hp.ne']
  | invQ => simp [compile,Poly.eval,Frac.Good,Frac.den,cv,hq.ne']
  | invG => simp [compile,Poly.eval,Frac.Good,Frac.den,cv,hg.ne']
  | var | num _ | ofScalar _ => simp [compile,Poly.eval,Frac.Good,Frac.den,cv]

noncomputable def total (x : ℝ) := denP x^4*denQ x*denG x^4

theorem total_pos (hx : 0≤x) (hx' : x≤1) : 0<total x := by
  obtain ⟨hp,hq,hg⟩ := den_pos hx hx'
  unfold total
  positivity

theorem total_zero : total 0=1 := by norm_num [total,denP,denQ,denG]

theorem total_cont : Continuous total := by
  unfold total denP denQ denG
  fun_prop

theorem clear_eq (hx : 0≤x) (hx' : x≤1) {p : Poly Coeff} (h : fits p) :
    cv x (clear p)=total x*p.eval Coeff.val x := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at h
  simpa only [clear,total,pow_one] using
    (compile_good hx hx' p).more h.1.1.1 h.1.1.2 h.1.2

theorem clear_len {p : Poly Coeff} (h : fits p) : (clear p).length≤21 := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.2

#print axioms Frac.Good
#print axioms Frac.Good.more
#print axioms Frac.Good.add
#print axioms Frac.Good.neg
#print axioms Frac.Good.mul
#print axioms Frac.Good.pow
#print axioms den_pos
#print axioms compile_good
#print axioms total
#print axioms total_pos
#print axioms total_zero
#print axioms total_cont
#print axioms clear_eq
#print axioms clear_len

end KuramotoCore.Round12.SmallSign
