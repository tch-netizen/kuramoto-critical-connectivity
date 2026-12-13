import SmallSignFastArm

namespace KuramotoCore.Round12.SmallSign
namespace Fast
open Finset
noncomputable section

structure Witness (l : Terms Coeff) where
  Z : Bool→Cell→ℕ
  R : Cell→ℝ
  cost (neg : Bool) : ∑p, Z neg p≤sized l
  est (p : Cell) : (Z false p:ℝ)-Z true p≤(unit:ℝ)^2*R p
  digits (neg : Bool) (x y : ℕ) :
    feature neg x y l=∑p,Z neg p*x^p.1.val*y^p.2.val
  spread (neg : Bool) (x y : ℕ) : faster neg x y l=feature neg x y l
  real (x y : ℝ) (hx : 0≤x) (hx' : x≤1) (hy : 0≤y) (hy' : y≤1) :
    total x*total y*evalTerms Coeff.val x y l=∑p,R p*x^p.1.val*y^p.2.val

theorem single_witness (t : Term) (hx : fits t.2.1) (hy : fits t.2.2)
    (hok : (left t).ok) (hcx : (left t).cap<B) (hcy : (right t).cap<B) :
    Nonempty (Witness [t]) := by
  obtain ⟨p,n,hp,he⟩ := ((scalar_valid t.1).mul (clear_valid hx)) hok
  obtain ⟨q,m,hq,he'⟩ := clear_valid hy (clear_ok hy)
  change Link (left t) p n at hp
  change Link (right t) q m at hq
  refine ⟨⟨fun neg=>if neg then arm p.hi m.hi n.hi q.hi else arm p.lo q.lo n.lo m.lo,
    actualArm p n q m,?_,arm_bound p n q m,?_,?_,?_⟩⟩
  · intro neg
    have h := arm_cap hp hq
    simp only [sized,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    cases neg
    · exact (Nat.le_add_right _ _).trans h
    · exact (Nat.le_add_left _ _).trans h
  · intro neg x y
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := link_expand hp hcx x
    obtain ⟨h₅,h₆,h₇,h₈,_⟩ := link_expand hq hcy y
    cases neg <;>
      simp only [feature,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
        Bool.false_eq_true,if_false,if_true,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,arm_product]
  · intro neg x y
    obtain ⟨_,_,_,_,h₁,h₂,h₃,h₄⟩ := link_expand hp hcx x
    obtain ⟨_,_,_,_,h₅,h₆,h₇,h₈⟩ := link_expand hq hcy y
    simp only [faster,feature,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]
  · intro x y ha ha' hb hb'
    rw [actualArm_product,he x ha ha',he' y hb hb']
    change total x*total y*(t.1.val*t.2.1.eval Coeff.val x*t.2.2.eval Coeff.val y+0)=_
    ring

theorem witness {l : Terms Coeff} {k : ℕ} (h : ready l k) : Nonempty (Witness l) := by
  induction l with
  | nil =>
    refine ⟨⟨fun _ _=>0,fun _=>0,?_,?_,?_,?_,?_⟩⟩ <;>
      intros <;> simp [sized,feature,faster]
  | cons t l ih =>
    simp only [ready,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hx,hy⟩,hok⟩,hcx⟩,hcy⟩,hl⟩,hk⟩,hs⟩ := h
    obtain ⟨A⟩ := single_witness t hx hy hok hcx hcy
    have hsize : sized (t::l)=sized [t]+sized l := by
      simp [sized]
    obtain ⟨D⟩ := ih (by
      simp only [ready,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨hl,hk⟩,(Nat.le_add_left _ _).trans (hsize ▸ hs)⟩)
    refine ⟨⟨fun n p=>A.Z n p+D.Z n p,fun p=>A.R p+D.R p,?_,?_,?_,?_,?_⟩⟩
    · intro n
      rw [sum_add_distrib,hsize]
      exact Nat.add_le_add (A.cost n) (D.cost n)
    · intro i
      simp only [Nat.cast_add,mul_add]
      linarith only [A.est i,D.est i]
    · intro n x y
      have eh : feature n x y (t::l)=feature n x y [t]+feature n x y l := by simp [feature]
      simp only [eh,A.digits,D.digits,add_mul,sum_add_distrib]
    · intro n x y
      have eh : feature n x y (t::l)=feature n x y [t]+feature n x y l := by simp [feature]
      have ef : faster n x y (t::l)=faster n x y [t]+faster n x y l := by simp [faster]
      rw [eh,ef,A.spread,D.spread]
    · intro x y ha ha' hb hb'
      rw [show evalTerms Coeff.val x y (t::l)=evalTerms Coeff.val x y [t]+
        evalTerms Coeff.val x y l from evalTerms_append _ _ _ [t] l,mul_add,
        A.real x y ha ha' hb hb',D.real x y ha ha' hb hb']
      simp only [add_mul,sum_add_distrib]

end

#print axioms Witness
#print axioms single_witness
#print axioms witness

end Fast
end KuramotoCore.Round12.SmallSign
