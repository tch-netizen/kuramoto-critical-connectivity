import SmallArcNode

noncomputable section
namespace KuramotoCore.Round12.SmallArc.Trial
open Arc

variable (t : Trial) {P Q : Point}

theorem node_U (hp : P.Valid) : (t.node P).U=1/P.u^2 :=
  (eq_div_iff (sq_pos_of_pos hp.pos).ne').mpr ((mul_comm _ _).trans (unit_z hp))

theorem node_disp (hp : P.Valid) : t.disp P=P.u^2 • (t.node P).J t := by
  rw [t.disp_T hp,Node.J,smul_smul]
  change (P.u*P.x) • t.T P=(P.u^2*P.z) • t.T P
  rw [sq,mul_assoc,uz hp]

set_option maxHeartbeats 1800000

theorem node_common (hp : P.Valid) (hq : Q.Valid) (a : ℝ) :
    t.commonN (t.node P) (t.node Q) a=(t.common P Q-a)/(P.u^2*Q.u^2) := by
  unfold commonN
  dsimp only
  rw [t.common_eq,t.node_disp hp,t.node_disp hq,t.node_U hp,t.node_U hq]
  simp only [dot_mul,dot_mul']
  change (t.dot (basis P.i-basis Q.i) (basis P.i-basis Q.i)-a)*(1/P.u^2)*(1/Q.u^2)+
    2*t.dot (basis P.i-basis Q.i) ((t.node P).J t)*(1/Q.u^2)-
    2*(1/P.u^2)*t.dot (basis P.i-basis Q.i) ((t.node Q).J t)-
    2*t.dot ((t.node P).J t) ((t.node Q).J t)=_
  field_simp [hp.pos.ne',hq.pos.ne']
  ring

theorem node_straight (hp : P.Valid) (hq : Q.Valid) :
    (P.u*Q.u)^3*t.straightN (t.node P) (t.node Q)=t.straight P Q := by
  rw [straightN,t.node_common hp hq,t.node_U hp,t.node_U hq]
  dsimp only [node]
  unfold straight Point.D inner
  rw [←uz hp,←uz hq]
  field_simp [hp.pos.ne',hq.pos.ne']
  ring_nf
  field_simp [hp.pos.ne',hq.pos.ne']
  ring

theorem node_turn (hp : P.Valid) (hq : Q.Valid) :
    (P.u*Q.u)^3*t.turnN (t.node P) (t.node Q)=t.turn P Q := by
  have hc := (eq_div_iff (mul_pos (sq_pos_of_pos hp.pos) (sq_pos_of_pos hq.pos)).ne').mp
    (t.node_common hp hq 2)
  have hu : P.u^2*(t.node P).U=1 := unit_z hp
  have hv : Q.u^2*(t.node Q).U=1 := unit_z hq
  rw [turnN,turn]
  unfold Point.D outer
  rw [←uz hp,←uz hq]
  dsimp only [node] at hc hu hv ⊢
  linear_combination
    P.u^3*P.z^2*Q.u*(t.I P-Q.z*t.Q P)*hv+
    Q.u^3*Q.z^2*P.u*(P.z*t.Q Q-t.I Q)*hu+
    P.u*Q.u*(P.z-Q.z)*hc

theorem node_raw (ht : t.Sane) (hp : P.Valid) (hq : Q.Valid) :
    (P.u*Q.u)^3*t.rawN (t.node P) (t.node Q)=t.field.raw P Q := by
  rw [rawN,t.raw_eq ht hp hq]
  rw [mul_add,mul_add,mul_left_comm _ (S _),mul_left_comm _ (C _),t.node_turn hp hq,
    t.node_straight hp hq]
  dsimp only [node,Node.iu3]
  congr 2
  unfold Point.D
  rw [←uz hp,←uz hq]
  field_simp [hp.pos.ne',hq.pos.ne']
  ring

theorem node_charge (ht : t.Sane) (hp : P.Valid) (hq : Q.Valid) :
    (P.u*Q.u)^3*t.chargeN (t.node P) (t.node Q)=Arc.sign P Q*t.field.raw P Q-
      (if Q.i-P.i=2 then 79/1000 else 0) := by
  have h : (P.u*Q.u)^3*((t.node P).iu3*(t.node Q).iu3)=1 := by
    change (P.u*Q.u)^3*(1/P.u^3*(1/Q.u^3))=1
    field_simp [hp.pos.ne',hq.pos.ne']
    ring
  rw [←t.node_raw ht hp hq,chargeN,Arc.sign,ideal]
  change (P.u*Q.u)^3*(if Q.i-P.i=2 then _ else _) = _
  split
  · linear_combination -79/1000*h
  · ring

theorem node_eq (hp : P.Valid) (hq : Q.Valid) :
    (P.u*Q.u)^3*t.eqN (t.node P) (t.node Q)=t.payment P Q-35/1000*P.D*Q.D := by
  rw [eqN,payment]
  change (P.u*Q.u)^3*(-(P.z^2*Q.z^2*(t.kernel P Q+35/1000))+
    (P.z^2*t.B P*(1/Q.u^3)+1/P.u^3*(Q.z^2*t.B Q))/totalCap)=_
  unfold Point.D totalCap
  rw [←uz hp,←uz hq]
  field_simp [hp.pos.ne',hq.pos.ne']
  ring

end KuramotoCore.Round12.SmallArc.Trial
end

#print axioms KuramotoCore.Round12.SmallArc.Trial.node_charge
#print axioms KuramotoCore.Round12.SmallArc.Trial.node_eq
