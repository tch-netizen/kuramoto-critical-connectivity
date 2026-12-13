import SmallArcSolo

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Arc

namespace Trial
variable (t : Trial) {U W : Point}

def common (U W : Point) := t.field.dist U W-t.normD U-t.normD W

def straight (U W : Point) :=
  U.D*t.Q U*W.u+W.D*t.Q W*U.u+U.D*t.I U*W.x+W.D*t.I W*U.x-
  4*U.x*W.x+inner U W*t.common U W

def turn (U W : Point) :=
  U.D*t.I U*W.u-W.D*t.I W*U.u-U.D*t.Q U*W.x+W.D*t.Q W*U.x+
  outer U W*(t.common U W-2)

theorem straight_eq (ht : t.Sane) (hu : U.Valid) (hw : W.Valid) :
    inner U W*t.field.dist U W+outer U W*(t.force U-t.force W)=t.straight U W := by
  unfold straight common inner outer
  linear_combination W.u*t.cancel_Q ht hu+W.x*t.cancel_I hu+
    U.u*t.cancel_Q ht hw+U.x*t.cancel_I hw

theorem turn_eq (ht : t.Sane) (hu : U.Valid) (hw : W.Valid) :
    outer U W*t.field.dist U W-inner U W*(t.force U-t.force W)=t.turn U W := by
  unfold turn common inner outer
  linear_combination W.u*t.cancel_I hu-W.x*t.cancel_Q ht hu-
    U.u*t.cancel_I hw+U.x*t.cancel_Q ht hw

theorem raw_eq (ht : t.Sane) (hu : U.Valid) (hw : W.Valid) :
    t.field.raw U W=t.p U*U.D+t.p W*W.D+
      C (W.i-U.i)*t.straight U W+S (W.i-U.i)*t.turn U W := by
  rw [←t.straight_eq ht hu hw,←t.turn_eq ht hu hw]
  unfold Field.raw cosPair sinPair
  change t.p U*U.D+t.p W*W.D+_* (t.force U-t.force W)+_ = _
  ring

theorem common_eq (U W : Point) :
    t.common U W=t.dot (basis U.i-basis W.i) (basis U.i-basis W.i)+
      2*t.dot (basis U.i-basis W.i) (t.disp U)-
      2*t.dot (basis U.i-basis W.i) (t.disp W)-
      2*t.dot (t.disp U) (t.disp W) := by
  have h : t.f U-t.f W=(basis U.i-basis W.i)+(t.disp U-t.disp W) := by
    unfold disp
    abel
  change t.dot (t.f U-t.f W) (t.f U-t.f W)-t.normD U-t.normD W=_
  rw [h,normD,normD]
  generalize basis U.i-basis W.i=a
  simp only [dot_add,dot_add',dot_sub,dot_sub']
  rw [dot_comm t (t.disp U) a,dot_comm t (t.disp W) a,dot_comm t (t.disp W) (t.disp U)]
  ring

theorem common_same (h : W.i-U.i=0) :
    t.common U W= -2*t.dot (t.disp U) (t.disp W) := by
  rw [common_eq,sub_eq_zero.mp h,sub_self]
  have hz (x : Vec) : t.dot 0 x=0 := by
    change t.wx*0*x.1+t.wy*0*x.2=0
    ring
  simp only [hz]
  ring

theorem common_next (ht : t.Sane) (h : W.i-U.i=1) :
    t.common U W-2= -2*t.dot (step U.i) (t.disp U)+
      2*t.dot (step U.i) (t.disp W)-2*t.dot (t.disp U) (t.disp W) := by
  have hh : W.i=U.i+1 := by rw [add_comm,←h,sub_add_cancel]
  have he : basis U.i-basis W.i=(-1:ℝ) • step U.i := by
    rw [hh,step,neg_one_smul,neg_sub]
  rw [common_eq,he]
  simp only [dot_mul,dot_mul',step_norm t ht]
  ring

theorem displacement_dot (hu : U.Valid) (hw : W.Valid) :
    inner U W*t.dot (t.disp U) (t.disp W)=
      U.x*W.x*t.dot (t.k U.i) (t.k W.i)-
      U.x*W.D*t.dot (t.k U.i) (t.r W)-W.x*U.D*t.dot (t.k W.i) (t.r U)+
      U.D*W.D*(t.dot (t.r U) (t.r W)+t.dot (t.T U) (t.T W)) := by
  have he : inner U W*t.dot (t.disp U) (t.disp W)=
      t.dot (U.u • t.disp U) (W.u • t.disp W)+t.dot (U.x • t.disp U) (W.x • t.disp W) := by
    simp only [inner,dot_mul,dot_mul']
    ring
  rw [he,t.u_disp hu,t.u_disp hw,t.x_disp hu,t.x_disp hw]
  simp only [dot_mul,dot_mul',dot_sub,dot_sub']
  rw [dot_comm t (t.r U) (t.k W.i)]
  ring

theorem displacement_cross (hu : U.Valid) (hw : W.Valid) :
    outer U W*t.dot (t.disp U) (t.disp W)=
      W.x*U.D*t.dot (t.k W.i) (t.T U)-U.x*W.D*t.dot (t.k U.i) (t.T W)-
      U.D*W.D*(t.dot (t.T U) (t.r W)-t.dot (t.r U) (t.T W)) := by
  have he : outer U W*t.dot (t.disp U) (t.disp W)=
      t.dot (U.x • t.disp U) (W.u • t.disp W)-t.dot (U.u • t.disp U) (W.x • t.disp W) := by
    simp only [outer,dot_mul,dot_mul']
    ring
  rw [he,t.u_disp hu,t.u_disp hw,t.x_disp hu,t.x_disp hw]
  simp only [dot_mul,dot_mul',dot_sub,dot_sub']
  rw [dot_comm t (t.T U) (t.k W.i)]
  ring

theorem step_cross (hu : U.Valid) (hw : W.Valid) (v : Vec) :
    outer U W*(t.dot v (t.disp U)-t.dot v (t.disp W)) =
      W.u*U.D*t.dot v (t.T U)+U.u*W.D*t.dot v (t.T W)-
      W.x*(U.x*t.dot v (t.k U.i)-U.D*t.dot v (t.r U))-
      U.x*(W.x*t.dot v (t.k W.i)-W.D*t.dot v (t.r W)) := by
  have he : outer U W*(t.dot v (t.disp U)-t.dot v (t.disp W))=
      W.u*t.dot v (U.x • t.disp U)+U.u*t.dot v (W.x • t.disp W)-
      W.x*t.dot v (U.u • t.disp U)-U.x*t.dot v (W.u • t.disp W) := by
    simp only [outer,dot_mul']
    ring
  rw [he,t.u_disp hu,t.u_disp hw,t.x_disp hu,t.x_disp hw]
  simp only [dot_mul',dot_sub',mul_assoc]

end Trial
end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.Trial.raw_eq
#print axioms KuramotoCore.Round12.SmallArc.Trial.common_eq
#print axioms KuramotoCore.Round12.SmallArc.Trial.displacement_cross
