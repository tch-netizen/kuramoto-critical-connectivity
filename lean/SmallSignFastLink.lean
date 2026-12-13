import SmallSignFastJoin

namespace KuramotoCore.Round12.SmallSign
namespace Fast
open Finset
noncomputable section

structure Link (a : Blk) (p n : Band) : Prop where
  wp : uw p.lo=a.lo
  wP : uw p.hi=a.hi
  wn : uw n.lo=a.nl
  wN : uw n.hi=a.nh
  lp : Limited p.hi a.degree
  ln : Limited n.hi a.degree
  cap : um p.hi+um n.hi≤a.cap

variable {a b : Blk} {p n q m : Band}

theorem Link.neg (h : Link a p n) : Link a.neg n p :=
  ⟨h.wn,h.wN,h.wp,h.wP,h.ln,h.lp,by rw [add_comm]; exact h.cap⟩

theorem Limited.add {f g : Vec} {d e : ℕ} (hf : Limited f d) (hg : Limited g e) :
    Limited (fun i=>f i+g i) (max d e) := by
  intro i hi
  change f i+g i=0
  rw [hf i (by omega),hg i (by omega),zero_add]

theorem Link.add (ha : Link a p n) (hb : Link b q m) :
    Link (a.add b) (p.add q) (n.add m) := by
  refine ⟨?_,?_,?_,?_,ha.lp.add hb.lp,ha.ln.add hb.ln,?_⟩
  · simp only [Band.add,uw_add,Blk.add,ha.wp,hb.wp]
  · simp only [Band.add,uw_add,Blk.add,ha.wP,hb.wP]
  · simp only [Band.add,uw_add,Blk.add,ha.wn,hb.wn]
  · simp only [Band.add,uw_add,Blk.add,ha.wN,hb.wN]
  · simp only [Band.add,um_add,Blk.add]
    have := ha.cap
    have := hb.cap
    omega

theorem Band.um_le (f : Band) : um f.lo≤um f.hi :=
  sum_le_sum (fun i _=>f.le i)

theorem Band.fit_join (hp : Limited p.hi a.degree) (hn : Limited n.hi a.degree)
    (hq : Limited q.hi b.degree) (hm : Limited m.hi b.degree)
    (h : a.degree+b.degree≤20) (h' : um p.hi*um q.hi+um n.hi*um m.hi≤2^399) :
    uw (p.join q n m).lo=rounded false (uw p.lo*uw q.lo+uw n.lo*uw m.lo) ∧
    uw (p.join q n m).hi=rounded true (uw p.hi*uw q.hi+uw n.hi*uw m.hi) := by
  have hl : um (cross p.lo q.lo n.lo m.lo)≤2^399 :=
    (um_cross _ _ _ _).trans ((Nat.add_le_add (Nat.mul_le_mul p.um_le q.um_le)
      (Nat.mul_le_mul n.um_le m.um_le)).trans h')
  have hu : um (cross p.hi q.hi n.hi m.hi)≤2^399 := (um_cross _ _ _ _).trans h'
  constructor
  · rw [←uw_cross (p.limited_lower hp) (q.limited_lower hq)
      (n.limited_lower hn) (m.limited_lower hm) h,uw_round hl]
    rfl
  · rw [←uw_cross hp hq hn hm h,uw_round hu]
    rfl

theorem Link.mul (ha : Link a p n) (hb : Link b q m) (h : a.degree+b.degree≤20)
    (hsize : a.cap*b.cap≤2^399) :
    Link (a.mul b) (p.join q n m) (p.join m n q) := by
  have hv := Nat.mul_le_mul ha.cap hb.cap
  rw [add_mul,mul_add,mul_add] at hv
  have hs := hv.trans hsize
  obtain ⟨h₁,h₂⟩ := Band.fit_join ha.lp ha.ln hb.lp hb.ln h (by omega)
  obtain ⟨h₃,h₄⟩ := Band.fit_join ha.lp ha.ln hb.ln hb.lp h (by omega)
  refine ⟨?_,?_,?_,?_,p.join_limited q n m ha.lp hb.lp ha.ln hb.ln,
    p.join_limited m n q ha.lp hb.ln ha.ln hb.lp,?_⟩
  · simpa only [ha.wp,ha.wn,hb.wp,hb.wn] using h₁
  · simpa only [ha.wP,ha.wN,hb.wP,hb.wN] using h₂
  · simpa only [ha.wp,ha.wn,hb.wp,hb.wn] using h₃
  · simpa only [ha.wP,ha.wN,hb.wP,hb.wN] using h₄
  · have ht := Nat.add_le_add (p.join_mass q n m) (p.join_mass m n q)
    rw [←mul_add] at ht
    change _≤a.cap*b.cap/unit+42
    have hu : unit*(um (p.join q n m).hi+um (p.join m n q).hi)≤a.cap*b.cap+unit*42 := by omega
    have hv' := (Nat.le_div_iff_mul_le unit_pos).mpr
      (show (um (p.join q n m).hi+um (p.join m n q).hi)*unit≤a.cap*b.cap+unit*42 by
        rw [mul_comm]; exact hu)
    rwa [Nat.add_mul_div_left _ _ unit_pos] at hv'

end

#print axioms Link
#print axioms Link.neg
#print axioms Limited.add
#print axioms Link.add
#print axioms Band.um_le
#print axioms Band.fit_join
#print axioms Link.mul

end Fast
end KuramotoCore.Round12.SmallSign
