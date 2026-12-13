import SmallSignFastCompile
import SmallSignFastSpread

namespace KuramotoCore.Round12.SmallSign
namespace Fast
open Finset
noncomputable section

def faster (neg : Bool) (x y : ℕ) (l : Terms Coeff) : ℕ :=
  (l.map fun t=>
    let a:=left t
    let b:=right t
    if neg then spread x a.hi*spread y b.nh+spread x a.nh*spread y b.hi
    else spread x a.lo*spread y b.lo+spread x a.nl*spread y b.nl).sum


def arm (a b c d : Vec) (i : Cell) :=
  a i.1*b i.2+c i.1*d i.2

theorem arm_mass (a b c d : Vec) : (∑i, arm a b c d i)=um a*um b+um c*um d := by
  rw [Fintype.sum_prod_type]
  unfold arm um
  rw [sum_mul,sum_mul]
  simp only [sum_add_distrib,mul_sum]

theorem arm_product (a b c d : Vec) (x y : ℕ) :
    (∑i, arm a b c d i*x^i.1.val*y^i.2.val)=
    (∑i,a i*x^i.val)*(∑j,b j*y^j.val)+(∑i,c i*x^i.val)*(∑j,d j*y^j.val) := by
  rw [Fintype.sum_prod_type,sum_mul,sum_mul]
  simp only [arm,←sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

def actualArm (p n q m : Band) (i : Cell) :=
  (p.val i.1-n.val i.1)*(q.val i.2-m.val i.2)

theorem actualArm_product (p n q m : Band) (x y : ℝ) :
    (∑i, actualArm p n q m i*x^i.1.val*y^i.2.val)=
    (p.ev x-n.ev x)*(q.ev y-m.ev y) := by
  rw [Fintype.sum_prod_type]
  simp only [Band.ev,←sum_sub_distrib]
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  unfold actualArm
  ring

theorem arm_bound (p n q m : Band) (i : Cell) :
    (arm p.lo q.lo n.lo m.lo i:ℝ)-arm p.hi m.hi n.hi q.hi i ≤
      (unit:ℝ)^2*actualArm p n q m i := by
  have low (a b : Band) :=
    mul_le_mul (a.lower i.1) (b.lower i.2) (Nat.cast_nonneg _)
      (mul_nonneg unit_pos_real.le (a.nonneg _))
  have high (a b : Band) :=
    mul_le_mul (a.upper i.1) (b.upper i.2) (mul_nonneg unit_pos_real.le (b.nonneg _))
      (Nat.cast_nonneg _)
  simp only [arm,actualArm,Nat.cast_add,Nat.cast_mul]
  exact (sub_le_sub (add_le_add (low p q) (low n m))
    (add_le_add (high p m) (high n q))).trans_eq (by ring)

theorem arm_cap {a b : Blk} {p n q m : Band} (ha : Link a p n) (hb : Link b q m) :
    (∑i, arm p.lo q.lo n.lo m.lo i)+(∑i, arm p.hi m.hi n.hi q.hi i)≤a.cap*b.cap := by
  rw [arm_mass,arm_mass]
  have h := Nat.mul_le_mul ha.cap hb.cap
  have h' := Nat.add_le_add (Nat.mul_le_mul p.um_le q.um_le) (Nat.mul_le_mul n.um_le m.um_le)
  rw [add_mul,mul_add,mul_add] at h
  omega

theorem link_expand {a : Blk} {p n : Band} (h : Link a p n) (h' : a.cap<B) (x : ℕ) :
    expand x a.lo=(∑i,p.lo i*x^i.val) ∧ expand x a.hi=(∑i,p.hi i*x^i.val) ∧
    expand x a.nl=(∑i,n.lo i*x^i.val) ∧ expand x a.nh=(∑i,n.hi i*x^i.val) ∧
    spread x a.lo=expand x a.lo ∧ spread x a.hi=expand x a.hi ∧
    spread x a.nl=expand x a.nl ∧ spread x a.nh=expand x a.nh := by
  have hp := lt_of_le_of_lt (Nat.le_add_right _ _) (h.cap.trans_lt h')
  have hn := lt_of_le_of_lt (Nat.le_add_left _ _) (h.cap.trans_lt h')
  have hp' := p.um_le.trans_lt hp
  have hn' := n.um_le.trans_lt hn
  rw [←h.wp,←h.wP,←h.wn,←h.wN]
  simp only [uw_expand hp,uw_expand hn,uw_expand hp',uw_expand hn',
    spread_eq _ hp,spread_eq _ hn,spread_eq _ hp',spread_eq _ hn',and_self]

end

#print axioms faster
#print axioms arm
#print axioms arm_mass
#print axioms arm_product
#print axioms actualArm
#print axioms actualArm_product
#print axioms arm_bound
#print axioms arm_cap
#print axioms link_expand

end Fast
end KuramotoCore.Round12.SmallSign
