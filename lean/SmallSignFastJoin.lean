import SmallSignFastBand
import SmallSignFastConv
import SmallSignFastWordProofs

namespace KuramotoCore.Round12.SmallSign
namespace Fast
open Finset
noncomputable section

theorem rd_low_unit (x : ℕ) : (rd 90 false x:ℝ)*unit≤x := by
  have h : rd 90 false x*unit≤x := by
    simpa only [rd,carry,Bool.false_eq_true,if_false,Nat.add_zero,unit] using
      Nat.div_mul_le_self x (2^90)
  exact_mod_cast h

theorem rd_high_unit (x : ℕ) : (x:ℝ)≤(rd 90 true x:ℝ)*unit := by
  have h : x≤rd 90 true x*unit := by
    rw [rd,carry,if_pos rfl,low_eq,unit]
    have h := (Nat.div_add_mod (x+(2^90-1)) (2^90))
    have h' := Nat.mod_lt (x+(2^90-1)) (show 0<2^90 by decide +kernel)
    rw [mul_comm]
    omega
  exact_mod_cast h

def cross (a b c d : Vec) (k : U) := conv a b k+conv c d k

theorem um_cross (a b c d : Vec) :
    um (cross a b c d)≤um a*um b+um c*um d := by
  unfold cross
  rw [um_add]
  exact Nat.add_le_add (um_conv a b) (um_conv c d)

variable {a b c d : Vec} {p q : ℕ}

theorem Limited.cross (ha : Limited a p) (hb : Limited b q)
    (hc : Limited c p) (hd : Limited d q) :
    Limited (cross a b c d) (p+q) := by
  intro i hi
  change Fast.conv a b i+Fast.conv c d i=0
  rw [ha.conv hb i hi,hc.conv hd i hi,zero_add]

theorem uw_cross (ha : Limited a p) (hb : Limited b q)
    (hc : Limited c p) (hd : Limited d q) (h : p+q≤20) :
    uw (cross a b c d)=uw a*uw b+uw c*uw d := by
  unfold cross
  rw [uw_add,uw_conv ha hb h,uw_conv hc hd h]

theorem rd_mass (a : Vec) :
    unit*um (fun i=>rd 90 true (a i))≤um a+unit*21 := by
  have h := sum_le_sum (s:=univ) (fun i _=>rd_bound 90 true (a i))
  simp only [←mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul] at h
  rw [mul_comm _ 21]
  exact h

variable (f g q₁ q₂ : Band)

def Band.join : Band where
  lo k := rd 90 false (cross f.lo g.lo q₁.lo q₂.lo k)
  hi k := rd 90 true (cross f.hi g.hi q₁.hi q₂.hi k)
  val k := f.times g k+q₁.times q₂ k
  lower k := by
    apply le_of_mul_le_mul_right _ unit_pos_real
    refine (rd_low_unit _).trans ?_
    rw [cross,Nat.cast_add]
    exact (add_le_add (f.times_lower g k) (q₁.times_lower q₂ k)).trans_eq (by ring)
  upper k := by
    apply le_of_mul_le_mul_right _ unit_pos_real
    refine le_trans ?_ (rd_high_unit _)
    rw [cross,Nat.cast_add]
    exact le_trans (le_of_eq (by ring)) (add_le_add (f.times_upper g k) (q₁.times_upper q₂ k))

theorem Band.join_ev (hf : Limited f.hi p) (hg : Limited g.hi q)
    (h₁ : Limited q₁.hi p) (h₂ : Limited q₂.hi q) (h : p+q≤20) (x : ℝ) :
    (f.join g q₁ q₂).ev x=f.ev x*g.ev x+q₁.ev x*q₂.ev x := by
  unfold Band.ev Band.join
  simp only [add_mul,sum_add_distrib]
  exact congrArg₂ (· + ·) (f.times_eq g hf hg h x) (q₁.times_eq q₂ h₁ h₂ h x)

theorem Band.join_limited (hf : Limited f.hi p) (hg : Limited g.hi q)
    (h₁ : Limited q₁.hi p) (h₂ : Limited q₂.hi q) :
    Limited (f.join g q₁ q₂).hi (p+q) := by
  intro i hi
  change rd 90 true (cross f.hi g.hi q₁.hi q₂.hi i)=0
  rw [hf.cross hg h₁ h₂ i hi]
  decide +kernel

theorem Band.join_mass :
    unit*um (f.join g q₁ q₂).hi≤um f.hi*um g.hi+um q₁.hi*um q₂.hi+unit*21 :=
  (rd_mass _).trans (Nat.add_le_add_right (um_cross _ _ _ _) _)

end

#print axioms rd_low_unit
#print axioms rd_high_unit
#print axioms cross
#print axioms um_cross
#print axioms Limited.cross
#print axioms uw_cross
#print axioms rd_mass
#print axioms Band.join
#print axioms Band.join_ev
#print axioms Band.join_limited
#print axioms Band.join_mass

end Fast
end KuramotoCore.Round12.SmallSign
