import SmallSignPair

namespace KuramotoCore.Round12.SmallSign
open Finset
noncomputable section

abbrev Term := Coeff × Poly Coeff × Poly Coeff

def checked (l : Terms Coeff) : Bool := l.all fun t=>fits t.2.1 && fits t.2.2

def col (t : Term) : Cs := (clear t.2.1).map fun a=>t.1*a
def row (t : Term) : Cs := clear t.2.2

def feature (neg : Bool) (x y : ℕ) (l : Terms Coeff) : ℕ :=
  (l.map fun t=>prodSum neg x y (col t) (row t)).sum

def packedCoeff (neg : Bool) (l : Terms Coeff) (p : Cell) : ℕ :=
  (l.map fun t=>pair neg (coeffAt (col t) p.1.val) (coeffAt (row t) p.2.val)).sum

def actual (l : Terms Coeff) (p : Cell) : ℝ :=
  (l.map fun t=>(coeffAt (col t) p.1.val).val*(coeffAt (row t) p.2.val).val).sum

variable {l : Terms Coeff} {x y : ℝ}

theorem chk_split {t : Term} (h : checked (t::l)) :
    (col t).length≤21 ∧ (row t).length≤21 ∧ fits t.2.1 ∧ fits t.2.2 ∧ checked l := by
  simp only [checked,List.all_cons,Bool.and_eq_true] at h
  exact ⟨by simpa only [col,List.length_map] using clear_len h.1.1,clear_len h.1.2,
    h.1.1,h.1.2,h.2⟩

theorem feature_eq (h : checked l) (neg : Bool) (x y : ℕ) :
    feature neg x y l=∑p : Cell,packedCoeff neg l p*x^p.1.val*y^p.2.val := by
  induction l with
  | nil => simp [feature,packedCoeff]
  | cons t l ih =>
    obtain ⟨hf,hg,_,_,hl⟩ := chk_split h
    change prodSum neg x y (col t) (row t)+feature neg x y l=_
    rw [prodSum_eq _ _ _ hf hg,ih hl]
    simp only [packedCoeff,List.map_cons,List.sum_cons,add_mul,sum_add_distrib]

theorem actual_eq (h : checked l) (hx : 0≤x) (hx' : x≤1) (hy : 0≤y) (hy' : y≤1) :
    total x*total y*evalTerms Coeff.val x y l=∑p : Cell,actual l p*x^p.1.val*y^p.2.val := by
  induction l with
  | nil => simp [actual]
  | cons t l ih =>
    obtain ⟨hf,hg,hu,hv,hl⟩ := chk_split h
    have h₁ : cv x (col t)=t.1.val*(total x*t.2.1.eval Coeff.val x) := by
      rw [col,cv_scale,clear_eq hx hx' hu]
    have h₂ : cv y (row t)=total y*t.2.2.eval Coeff.val y := clear_eq hy hy' hv
    have hmain : total x*total y*evalTerms Coeff.val x y (t::l)=
        cv x (col t)*cv y (row t)+total x*total y*evalTerms Coeff.val x y l := by
      change total x*total y*(t.1.val*t.2.1.eval Coeff.val x*t.2.2.eval Coeff.val y+
        evalTerms Coeff.val x y l)=_
      rw [h₁,h₂]; ring
    rw [hmain,ih hl,cv_eq hf,cv_eq hg]
    simp only [actual,List.map_cons,List.sum_cons,add_mul,sum_add_distrib]
    congr 1
    rw [Fintype.sum_prod_type,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring

theorem packedCoeff_le (l : Terms Coeff) (p : Cell) :
    (packedCoeff false l p:ℝ)-packedCoeff true l p≤(scale:ℝ)^2*actual l p := by
  induction l with
  | nil => simp [packedCoeff,actual]
  | cons t l ih =>
    have h := add_le_add
      (pair_lower (coeffAt (col t) p.1.val) (coeffAt (row t) p.2.val)) ih
    simp only [packedCoeff,actual,List.map_cons,List.sum_cons,Nat.cast_add,mul_add] at h ⊢
    linarith only [h]

end

#print axioms Term
#print axioms checked
#print axioms col
#print axioms row
#print axioms feature
#print axioms packedCoeff
#print axioms actual
#print axioms chk_split
#print axioms feature_eq
#print axioms actual_eq
#print axioms packedCoeff_le

end KuramotoCore.Round12.SmallSign
