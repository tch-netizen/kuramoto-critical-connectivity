import SmallSignClear
import SmallSignWalk

namespace KuramotoCore.Round12.SmallSign

open Finset
noncomputable section

/-- Signed interval channels for the positive and negative parts. -/
def pl (a : Coeff) := a.box.lo.toNat
def nl (a : Coeff) := (-a.box.hi).toNat
def ph (a : Coeff) := a.box.hi.toNat
def nh (a : Coeff) := (-a.box.lo).toNat

def pair (neg : Bool) (a b : Coeff) : ℕ :=
  if neg then ph a*nh b+nh a*ph b else pl a*pl b+nl a*nl b

private theorem split_pos (a : Coeff) :
    (pl a:ℝ)≤max (a.val*scale) 0 ∧ max (a.val*scale) 0≤(ph a:ℝ) ∧
    (nl a:ℝ)≤max (-(a.val*scale)) 0 ∧ max (-(a.val*scale)) 0≤(nh a:ℝ) := by
  have cast (z : ℤ) : (z.toNat:ℝ)=max (z:ℝ) 0 := by
    have h : (z.toNat:ℤ)=max z 0 := by omega
    rw [←Int.cast_natCast,h,Int.cast_max,Int.cast_zero]
  simp only [pl,ph,nl,nh,cast,Int.cast_neg]
  exact ⟨max_le_max a.fit.1 le_rfl,max_le_max a.fit.2 le_rfl,
    max_le_max (neg_le_neg a.fit.2) le_rfl,max_le_max (neg_le_neg a.fit.1) le_rfl⟩

theorem pair_lower (a b : Coeff) :
    (pair false a b:ℝ)-pair true a b≤(scale:ℝ)^2*(a.val*b.val) := by
  obtain ⟨ha,hb,hc,hd⟩ := split_pos a
  obtain ⟨he,hf,hg,hh⟩ := split_pos b
  have h₁ := add_le_add
    (mul_le_mul ha he (Nat.cast_nonneg _) (le_max_right _ _))
    (mul_le_mul hc hg (Nat.cast_nonneg _) (le_max_right _ _))
  have h₂ := add_le_add
    (mul_le_mul hb hh (le_max_right _ _) (Nat.cast_nonneg _))
    (mul_le_mul hd hf (le_max_right _ _) (Nat.cast_nonneg _))
  have h (z : ℝ) : max z 0-max (-z) 0=z := by
    rcases le_total z 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
  simp only [pair,Bool.false_eq_true,if_false,if_true,Nat.cast_add,Nat.cast_mul]
  apply (sub_le_sub h₁ h₂).trans
  have H := congrArg₂ (fun (u v : ℝ)=>u*v) (h (a.val*scale)) (h (b.val*scale))
  apply le_of_eq
  dsimp only at H
  linarith only [H]

def coeffAt : Cs → ℕ → Coeff
  | [],_ => 0
  | a::_,0 => a
  | _::l,n+1 => coeffAt l n

def series {R : Type} [CommSemiring R] (f : Coeff→R) (x : R) : Cs → R
  | [] => 0
  | a::b => f a+x*series f x b

theorem series_eq {R : Type} [CommSemiring R] (f : Coeff→R) (hf : f 0=0)
    {n : ℕ} {l : Cs} (hl : l.length≤n) (x : R) :
    series f x l=∑i : Fin n,f (coeffAt l i.val)*x^i.val := by
  induction n generalizing l with
  | zero =>
    have hh : l=[] := List.length_eq_zero_iff.mp (by omega)
    simp [hh,coeffAt,series]
  | succ n ih =>
    cases l with
    | nil => simp [coeffAt,hf,series]
    | cons a l =>
      rw [series,Fin.sum_univ_succ,ih (by simpa using hl),mul_sum]
      simp only [coeffAt,Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ',mul_left_comm]

theorem cv_eq {n : ℕ} {l : Cs} (hl : l.length≤n) (x : ℝ) :
    cv x l=∑i : Fin n,(coeffAt l i.val).val*x^i.val := by
  have h : ∀v,cv x v=series Coeff.val x v := by
    intro v
    induction v <;> simp [cv,series, *]
  rw [h,series_eq _ (by simp) hl]

def prodSum (neg : Bool) (x y : ℕ) (l r : Cs) :=
  if neg then series ph x l*series nh y r+series nh x l*series ph y r
  else series pl x l*series pl y r+series nl x l*series nl y r

abbrev Cell := Fin 21 × Fin 21

theorem prodSum_eq (neg : Bool) (x y : ℕ) {l r : Cs}
    (hl : l.length≤21) (hr : r.length≤21) :
    prodSum neg x y l r=
      ∑p : Cell,pair neg (coeffAt l p.1.val) (coeffAt r p.2.val)*x^p.1.val*y^p.2.val := by
  rw [Fintype.sum_prod_type]
  have h₁ : pl 0=0 := rfl
  have h₂ : nl 0=0 := rfl
  have h₃ : ph 0=0 := rfl
  have h₄ : nh 0=0 := rfl
  cases neg <;>
    simp only [prodSum,pair,Bool.false_eq_true,if_false,if_true,
      series_eq pl h₁ hl,series_eq nl h₂ hl,series_eq ph h₃ hl,series_eq nh h₄ hl,
      series_eq pl h₁ hr,series_eq nl h₂ hr,series_eq ph h₃ hr,series_eq nh h₄ hr,
      sum_mul,mul_sum,←sum_add_distrib] <;>
    rw [sum_comm] <;> apply sum_congr rfl <;> intro i _ <;> apply sum_congr rfl <;> intro j _ <;> ring

end

#print axioms pl
#print axioms nl
#print axioms ph
#print axioms nh
#print axioms pair
#print axioms pair_lower
#print axioms coeffAt
#print axioms series
#print axioms series_eq
#print axioms cv_eq
#print axioms prodSum
#print axioms Cell
#print axioms prodSum_eq

end KuramotoCore.Round12.SmallSign
