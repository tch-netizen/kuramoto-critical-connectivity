import SmallArcSextic
import SmallArcModelCoeff

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open SmallSign Model

instance : Add (Sextic Coeff) := ⟨fun p q =>
  ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d,p.e+q.e,p.f+q.f,p.g+q.g⟩⟩

theorem Sextic.add_ev (p q : Sextic Coeff) (u t : ℝ) :
    (p+q).ev Coeff.val u t=p.ev Coeff.val u t+q.ev Coeff.val u t := by
  change ev Coeff.val ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d,p.e+q.e,p.f+q.f,p.g+q.g⟩ u t=_
  simp only [ev,Coeff.val_add]
  ring

namespace Scalar

abbrev Controls := Fin 5 → Coeff

def lift (g h : Controls) (b : Coeff) : Sextic Coeff :=
  ⟨g 0,
   2*g 0+20*g 1+h 0,
   g 0+40*g 1+150*g 2+h 0+20*h 1+b,
   20*g 1+300*g 2+500*g 3+20*h 1+150*h 2+20*b,
   150*g 2+1000*g 3+625*g 4+150*h 2+500*h 3+150*b,
   500*g 3+1250*g 4+500*h 3+625*h 4+500*b,
   625*g 4+625*h 4+625*b⟩

def ev4 (g : Controls) (u x : ℝ) :=
  (g 0).val*u^4+20*(g 1).val*x*u^3+150*(g 2).val*x^2*u^2+
    500*(g 3).val*x^3*u+625*(g 4).val*x^4

theorem ev4_eq (g : Controls) (x : ℝ) (hx : 0≤x) :
    ev4 g (1-x) x=(1+4*x)^4*b4 g (tau x) := by
  have hp : 0<1+4*x := by positivity
  unfold tau b4 ev4
  rw [show 1-5*x/(1+4*x)=(1-x)/(1+4*x) by field_simp; ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem lift_ev (g h : Controls) (b : Coeff) (u x : ℝ) :
    (lift g h b).ev Coeff.val u x=(u+x)^2*ev4 g u x+(u+x)*x*ev4 h u x+
      b.val*x^2*(u+5*x)^4 := by
  norm_num [Sextic.ev,lift,ev4]
  ring

theorem lift_eq (g h : Controls) (b : Coeff) (x : ℝ) (hx : 0≤x) :
    (lift g h b).ev Coeff.val (1-x) x=(1+4*x)^4*
      (b4 g (tau x)+x*b4 h (tau x)+b.val*x^2) := by
  rw [lift_ev,ev4_eq g x hx,ev4_eq h x hx,sub_add_cancel,show 1-x+5*x=1+4*x by ring]
  ring

theorem quart_add (f g : Controls) (t : ℝ) :
    b4 (fun k=>f k+g k) t=b4 f t+b4 g t := by
  simp only [b4,Coeff.val_add]
  ring

theorem quart_sub (f g : Controls) (t : ℝ) :
    b4 (fun k=>f k-g k) t=b4 f t-b4 g t := by
  simp only [b4,Coeff.val_sub]
  ring

theorem quart_scale (v : Coeff) (g : Controls) (t : ℝ) :
    b4 (fun k=>v*g k) t=v.val*b4 g t := by
  unfold b4
  simp only [Coeff.val_mul]
  ring

theorem quart_const (v : Coeff) (t : ℝ) : b4 (fun _=>v) t=v.val := by
  unfold b4
  ring

def elevated (v : Fin 2 → Coeff) : Controls := fun i=>
  if i=0 then v 0 else if i=1 then (3*v 0+v 1)*Coeff.rat 1 4 else
  if i=2 then (v 0+v 1)*Coeff.rat 1 2 else
  if i=3 then (v 0+3*v 1)*Coeff.rat 1 4 else v 1

theorem quart_elevated (v : Fin 2 → Coeff) (t : ℝ) :
    b4 (elevated v) t=b1 v t := by
  norm_num [b4,b1,
    show elevated v 0=v 0 by rfl,
    show elevated v 1=(3*v 0+v 1)*Coeff.rat 1 4 by rfl,
    show elevated v 2=(v 0+v 1)*Coeff.rat 1 2 by rfl,
    show elevated v 3=(v 0+3*v 1)*Coeff.rat 1 4 by rfl,
    show elevated v 4=v 1 by rfl]
  ring

end Scalar
end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.Scalar.lift_eq
#print axioms KuramotoCore.Round12.SmallArc.Scalar.quart_elevated
