import SmallJetPath

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Current (Four)

open Arc SmallSign

namespace Jet

variable (t : Trial) (X Y : Node) (u v r : ℝ)

def price :=
  u^2*X.p*Y.iu3+X.iu3*(v^2*Y.p)

def same :=
  u^2*X.Q*Y.U+X.U*(v^2*Y.Q)+r*u^2*X.I*(v*Y.U)+r*u*X.U*(v^2*Y.I)-
    4*(u*X.U)*(v*Y.U)+(1+r^2*u*v)*(-2*u*v*t.dot (X.T t) (Y.T t))

def common :=
  let d := basis X.i-basis Y.i
  2*u*t.dot d (X.T t)*Y.U-2*X.U*v*t.dot d (Y.T t)-
    2*r*u*v*t.dot (X.T t) (Y.T t)

def turn :=
  u^2*X.I*Y.U-X.U*(v^2*Y.I)-r*u^2*X.Q*(v*Y.U)+r*u*X.U*(v^2*Y.Q)+
    (u-v)*common t X Y u v r

theorem adjacent_distance (ht : t.Sane) (i j : Fin 4) (h : j-i=1 ∨ j-i=3) :
    t.dot (basis i-basis j) (basis i-basis j)=2 := by
  have hh : ∀a b : Fin 4,b-a=1 ∨ b-a=3 → b=a+1 ∨ b=a+3 := by decide
  rcases hh i j h with e|e
  · rw [e]
    have he : basis i-basis (i+1)=(-1:ℝ) • step i := by simp [step]
    rw [he,Trial.dot_mul,Trial.dot_mul',t.step_norm ht]
    norm_num
  · rw [e,←Trial.back_step]
    exact t.step_norm ht _

variable {t X Y u v r}

theorem turn_scaled (ht : t.Sane) (hx : X.z=r*u) (hy : Y.z=r*v)
    (h : Y.i-X.i=1 ∨ Y.i-X.i=3) :
    t.chargeN X Y=r^2*(price X Y u v+S (Y.i-X.i)*turn t X Y u v r) := by
  have hn : Y.i-X.i≠2 := by rcases h with hh|hh <;> rw [hh] <;> decide
  have hc : C (Y.i-X.i)=0 := by rcases h with hh|hh <;> rw [hh] <;> rfl
  have he : t.commonN X Y 2=r*common t X Y u v r := by
    simp only [Trial.commonN,adjacent_distance t ht X.i Y.i h,Node.J,Trial.dot_mul',
      Trial.dot_mul,hx,hy,common]
    ring
  rw [Trial.chargeN,if_neg hn,Trial.rawN,hc,Trial.turnN,he,turn,price,hx,hy]
  ring

theorem same_scaled (hx : X.z=r*u) (hy : Y.z=r*v) (h : Y.i=X.i) :
    t.chargeN X Y=r^2*(price X Y u v+same t X Y u v r) := by
  have hd : ∀V,t.dot (0:Vec) V=0 := by intro V; simp [Trial.dot]
  have he : t.commonN X Y 0=r^2*(-2*u*v*t.dot (X.T t) (Y.T t)) := by
    simp only [Trial.commonN,h,sub_self,hd,Node.J,Trial.dot_mul',Trial.dot_mul,hx,hy]
    ring
  rw [Trial.chargeN,h,sub_self,if_neg (by decide : (0:Fin 4)≠2),Trial.rawN,h,sub_self,
    show C 0=1 by rfl,show S 0=0 by rfl,Trial.straightN,he,same,price,hx,hy]
  ring

end Jet

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.Jet.adjacent_distance
#print axioms KuramotoCore.Round12.SmallArc.Jet.turn_scaled
#print axioms KuramotoCore.Round12.SmallArc.Jet.same_scaled
