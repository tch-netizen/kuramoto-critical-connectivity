import SmallSignCoeff

namespace KuramotoCore.Round12.SmallArc
open SmallSign

structure Sextic (R : Type) where
  a : R
  b : R
  c : R
  d : R
  e : R
  f : R
  g : R

namespace Sextic

variable {R : Type}

noncomputable def ev (v : R → ℝ) (p : Sextic R) (u t : ℝ) :=
  v p.a*u^6 + v p.b*(u^5*t) + v p.c*(u^4*t^2) + v p.d*(u^3*t^3) +
    v p.e*(u^2*t^4) + v p.f*(u*t^5) + v p.g*t^6

def left (p : Sextic ℤ) : Sextic ℤ :=
  ⟨64*p.a,
   32*(6*p.a+p.b),
   16*(15*p.a+5*p.b+p.c),
   8*(20*p.a+10*p.b+4*p.c+p.d),
   4*(15*p.a+10*p.b+6*p.c+3*p.d+p.e),
   2*(6*p.a+5*p.b+4*p.c+3*p.d+2*p.e+p.f),
   p.a+p.b+p.c+p.d+p.e+p.f+p.g⟩

def flip (p : Sextic R) : Sextic R := ⟨p.g,p.f,p.e,p.d,p.c,p.b,p.a⟩

def allNonpos (p : Sextic ℤ) : Bool :=
  decide (p.a≤0) && decide (p.b≤0) && decide (p.c≤0) && decide (p.d≤0) &&
    decide (p.e≤0) && decide (p.f≤0) && decide (p.g≤0)

def check : ℕ → Sextic ℤ → Bool
  | 0,p => p.allNonpos
  | n+1,p => p.allNonpos || (check n p.left && check n p.flip.left)

noncomputable section

def Z (p : Sextic ℤ) := p.ev (fun a : ℤ=>(a:ℝ))

set_option maxHeartbeats 800000 in
theorem left_eq (p : Sextic ℤ) (u t : ℝ) : p.left.Z u t=p.Z (2*u+t) t := by
  simp only [Z,left,ev]
  push_cast
  ring

theorem flip_eq (p : Sextic ℤ) (u t : ℝ) : p.flip.Z u t=p.Z t u := by
  simp only [Z,flip,ev]
  ring

theorem nonpos {p : Sextic ℤ} (h : p.allNonpos) (u t : ℝ) (hu : 0≤u) (ht : 0≤t) :
    p.Z u t≤0 := by
  simp only [allNonpos,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩ := h
  simp only [Z,ev]
  repeat' apply add_nonpos
  all_goals apply mul_nonpos_of_nonpos_of_nonneg
  all_goals first | positivity | exact_mod_cast a | exact_mod_cast b | exact_mod_cast c |
    exact_mod_cast d | exact_mod_cast e | exact_mod_cast f | exact_mod_cast g

theorem check_sound {n : ℕ} {p : Sextic ℤ} (h : check n p) (u t : ℝ)
    (hu : 0≤u) (ht : 0≤t) : p.Z u t≤0 := by
  induction n generalizing p u t with
  | zero => exact nonpos h u t hu ht
  | succ n ih =>
    simp only [check,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h|⟨h,g⟩
    · exact nonpos h u t hu ht
    rcases le_total t u with he|he
    · have hr := ih h ((u-t)/2) t (by linarith) ht
      rwa [left_eq,show 2*((u-t)/2)+t=u by ring] at hr
    · have hr := ih g ((t-u)/2) u (by linarith) hu
      rwa [left_eq,flip_eq,show 2*((t-u)/2)+u=t by ring] at hr

def upper (p : Sextic Coeff) (zero : Bool) : Sextic ℤ :=
  ⟨if zero then 0 else p.a.box.hi,p.b.box.hi,p.c.box.hi,p.d.box.hi,
   p.e.box.hi,p.f.box.hi,p.g.box.hi⟩

theorem upper_sound {p : Sextic Coeff} {zero : Bool} {n : ℕ}
    (h : check n (p.upper zero)) (hz : zero=true → p.a.val=0)
    (u t : ℝ) (hu : 0≤u) (ht : 0≤t) : p.ev Coeff.val u t≤0 := by
  have ha : p.a.val*scale≤((p.upper zero).a:ℝ) := by
    cases zero
    · exact p.a.fit.2
    · simp [upper,hz rfl]
  have hs : 0<(scale:ℝ) := by exact_mod_cast scale_pos
  apply nonpos_of_mul_nonpos_left _ hs
  refine le_trans ?_ (check_sound h u t hu ht)
  simp only [Z,ev,add_mul,mul_right_comm _ _ (scale:ℝ)]
  repeat' apply add_le_add
  · exact mul_le_mul_of_nonneg_right ha (by positivity)
  · exact mul_le_mul_of_nonneg_right p.b.fit.2 (by positivity)
  · exact mul_le_mul_of_nonneg_right p.c.fit.2 (by positivity)
  · exact mul_le_mul_of_nonneg_right p.d.fit.2 (by positivity)
  · exact mul_le_mul_of_nonneg_right p.e.fit.2 (by positivity)
  · exact mul_le_mul_of_nonneg_right p.f.fit.2 (by positivity)
  · exact mul_le_mul_of_nonneg_right p.g.fit.2 (by positivity)

end
end Sextic
end KuramotoCore.Round12.SmallArc

#print axioms KuramotoCore.Round12.SmallArc.Sextic.upper_sound
