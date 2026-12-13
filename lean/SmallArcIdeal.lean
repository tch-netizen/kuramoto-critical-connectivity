import SmallArcKernels

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Arc
namespace Trial

variable (t : Trial) {U W : Point}

def part (U W : Point) :=
  U.D*t.coeff U W.i+U.D*W.D*t.D0 U W+U.D*W.x*t.vec U W.i-U.x*W.x*t.Gmat U.i W.i

theorem part_same (h : W.i-U.i=0) :
    t.part U W=U.D*(t.Q U+t.p U)+
    U.D*W.D*(-U.N*t.Q W-t.dot (t.r U) (t.r W)-t.dot (t.T U) (t.T W))+
    U.D*W.x*(t.I U+2*t.dot (t.k U.i) (t.r U))-U.x*W.x*t.a U.i := by
  unfold part coeff D0 vec Gmat
  rw [h,if_pos (sub_eq_zero.mp h).symm]
  rfl

theorem part_next (h : W.i-U.i=1) :
    t.part U W=U.D*t.right U+
    U.D*W.D*(-t.I U*W.N+2*(W.N*t.dot (step U.i) (t.T U)+U.N*t.dot (step U.i) (t.T W))+
      2*(t.dot (t.T U) (t.r W)-t.dot (t.r U) (t.T W)))+
    U.D*W.x*(-t.Q U-2*t.dot (step U.i) (t.r U)-2*t.dot (t.k W.i) (t.T U))-
    U.x*W.x*(-t.G U.i) := by
  have he : W.i=U.i+1 := by rw [add_comm,←h,sub_add_cancel]
  have hn : U.i≠W.i := fun hh=>by rw [hh,sub_self] at h; exact zero_ne_one h
  unfold part coeff D0 vec Gmat
  rw [h,if_neg hn,if_pos he.symm,he]
  rfl

theorem part_back (h : W.i-U.i=1) :
    t.part W U=W.D*t.left W+W.D*U.D*(t.I W*U.N)+
    W.D*U.x*(t.Q W-2*t.dot (step U.i) (t.r W)+2*t.dot (t.k U.i) (t.T W))-
    W.x*U.x*(-t.G U.i) := by
  have he : W.i=U.i+1 := by rw [add_comm,←h,sub_add_cancel]
  have hb : W.i+3=U.i := by rw [he,add_assoc,show (1:Fin 4)+3=0 from rfl,add_zero]
  have hn : U.i≠W.i := fun hh=>by rw [hh,sub_self] at h; exact zero_ne_one h
  have hr : U.i-W.i=3 := by rw [←neg_sub,h]; rfl
  have hq : W.i+1≠U.i := by
    intro hw
    rw [←hw,add_sub_cancel_left] at hr
    exact (by decide : (1:Fin 4)≠3) hr
  unfold part coeff D0 vec Gmat
  rw [hr,if_neg hn.symm,if_neg hq,if_pos he.symm,hb]
  rfl

theorem part_opp (h : W.i-U.i=2) : t.part U W=0 := by
  have hn : U.i≠W.i := fun hh=>by rw [hh,sub_self] at h; exact (by decide : (0:Fin 4)≠2) h
  have hq : U.i+1≠W.i := by
    intro hw
    rw [←hw,add_sub_cancel_left] at h
    exact (by decide : (1:Fin 4)≠2) h
  have hr : U.i-W.i=2 := by rw [←neg_sub,h]; rfl
  have hh : W.i+1≠U.i := by
    intro hw
    rw [←hw,add_sub_cancel_left] at hr
    exact (by decide : (1:Fin 4)≠2) hr
  unfold part coeff D0 vec Gmat
  rw [h,if_neg hn,if_neg hq,if_neg hh]
  change U.D*0+U.D*W.D*0+U.D*W.x*0-U.x*W.x*0=0
  ring

set_option maxHeartbeats 1000000

theorem split_same (ht : t.Sane) (hu : U.Valid) (hw : W.Valid) (h : W.i-U.i=0) :
    t.field.raw U W=t.part U W+t.part W U := by
  have he := sub_eq_zero.mp h
  rw [raw_eq t ht hu hw,part_same t h,part_same t (sub_eq_zero.mpr he.symm),h]
  change t.p U*U.D+t.p W*W.D+1*t.straight U W+0*t.turn U W=_
  rw [straight,common_same t h,dot_comm t (t.r W) (t.r U),dot_comm t (t.T W) (t.T U)]
  have hh := t.displacement_dot hu hw
  unfold a
  rw [he] at hh ⊢
  linear_combination -2*hh+U.D*t.Q U*hw.DN+W.D*t.Q W*hu.DN

theorem split_next (ht : t.Sane) (hu : U.Valid) (hw : W.Valid) (h : W.i-U.i=1) :
    t.field.raw U W=t.part U W+t.part W U := by
  have he : W.i=U.i+1 := by rw [add_comm,←h,sub_add_cancel]
  have hb : W.i+3=U.i := by rw [he,add_assoc,show (1:Fin 4)+3=0 from rfl,add_zero]
  rw [raw_eq t ht hu hw,part_next t h,part_back t h,h]
  change t.p U*U.D+t.p W*W.D+0*t.straight U W+1*t.turn U W=_
  rw [turn,common_next t ht h,G,gR,gL,←he,hb]
  have hp := t.price_prev W
  rw [hb] at hp
  linear_combination -2*t.displacement_cross hu hw-2*t.step_cross hu hw (step U.i)+
    U.D*t.price_next U+W.D*hp+
    U.D*(t.I U-2*t.dot (step U.i) (t.T U))*hw.DN+
    W.D*(-t.I W-2*t.dot (step U.i) (t.T W))*hu.DN

theorem raw_swap (U W : Point) : t.field.raw U W=t.field.raw W U := by
  have he : t.field.dist U W=t.field.dist W U := by
    change t.dot (t.f U-t.f W) (t.f U-t.f W)=t.dot (t.f W-t.f U) (t.f W-t.f U)
    simp only [dot_sub,dot_sub']
    ring
  unfold Field.raw
  rw [sin_swap,cos_swap,he]
  ring

theorem ideal_raw (ht : t.Sane) (hu : U.Valid) (hw : W.Valid) :
    ideal U W*t.field.raw U W=t.part U W+t.part W U := by
  unfold ideal
  generalize hr : W.i-U.i=r
  fin_cases r
  · exact (one_mul _).trans (t.split_same ht hu hw hr)
  · exact (one_mul _).trans (t.split_next ht hu hw hr)
  · have hh : U.i-W.i=2 := by rw [←neg_sub,hr]; rfl
    rw [part_opp t hr,part_opp t hh,add_zero]
    exact zero_mul _
  · have hh : U.i-W.i=1 := by rw [←neg_sub,hr]; rfl
    rw [raw_swap,split_next t ht hw hu hh,add_comm (t.part W U)]
    exact one_mul _

end Trial
end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.Trial.ideal_raw
