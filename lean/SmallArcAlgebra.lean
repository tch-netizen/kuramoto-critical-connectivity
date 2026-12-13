import SmallArcTrial

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Arc
namespace Trial

variable (t : Trial)

theorem dot_comm (a b : Vec) : t.dot a b=t.dot b a := by
  unfold dot
  ring

theorem dot_add (a b c : Vec) : t.dot (a+b) c=t.dot a c+t.dot b c := by
  change t.wx*(a.1+b.1)*c.1+t.wy*(a.2+b.2)*c.2=_
  unfold dot
  ring

theorem dot_sub (a b c : Vec) : t.dot (a-b) c=t.dot a c-t.dot b c := by
  change t.wx*(a.1-b.1)*c.1+t.wy*(a.2-b.2)*c.2=_
  unfold dot
  ring

theorem dot_mul (x : ℝ) (a b : Vec) : t.dot (x • a) b=x*t.dot a b := by
  change t.wx*(x*a.1)*b.1+t.wy*(x*a.2)*b.2=_
  unfold dot
  ring

theorem dot_add' (a b c : Vec) : t.dot a (b+c)=t.dot a b+t.dot a c := by
  rw [dot_comm,dot_add,dot_comm t b,dot_comm t c]

theorem dot_sub' (a b c : Vec) : t.dot a (b-c)=t.dot a b-t.dot a c := by
  rw [dot_comm,dot_sub,dot_comm t b,dot_comm t c]

theorem dot_mul' (x : ℝ) (a b : Vec) : t.dot a (x • b)=x*t.dot a b := by
  rw [dot_comm,dot_mul,dot_comm t b]

theorem weight_sum (ht : t.Sane) (i : Fin 4) :
    t.weight i+t.weight (i+1)=2 := by
  have hh := ht.2.2.1
  fin_cases i
  · change t.wx*1*1+t.wy*0*0+(t.wx*0*0+t.wy*1*1)=2
    linarith only [hh]
  · change t.wx*0*0+t.wy*1*1+(t.wx*(-1)*(-1)+t.wy*0*0)=2
    linarith only [hh]
  · change t.wx*(-1)*(-1)+t.wy*0*0+(t.wx*0*0+t.wy*(-1)*(-1))=2
    linarith only [hh]
  · change t.wx*0*0+t.wy*(-1)*(-1)+(t.wx*1*1+t.wy*0*0)=2
    linarith only [hh]

theorem dot_turn (i : Fin 4) : t.dot (basis (i+1)) (basis i)=0 := by
  fin_cases i
  · change t.wx*0*1+t.wy*1*0=0
    ring
  · change t.wx*(-1)*0+t.wy*0*1=0
    ring
  · change t.wx*0*(-1)+t.wy*(-1)*0=0
    ring
  · change t.wx*1*0+t.wy*0*(-1)=0
    ring

theorem back (i : Fin 4) : basis (i+3)=(-1:ℝ) • basis (i+1) := by
  rw [neg_one_smul]
  fin_cases i
  · change ((0,-1):Vec)= -((0,1):Vec)
    ext <;> norm_num
  · change ((1,0):Vec)= -((-1,0):Vec)
    ext <;> norm_num
  · change ((0,1):Vec)= -((0,-1):Vec)
    ext <;> norm_num
  · change ((-1,0):Vec)= -((1,0):Vec)
    ext <;> norm_num

theorem step_norm (ht : t.Sane) (i : Fin 4) : t.dot (step i) (step i)=2 := by
  have hw := t.weight_sum ht i
  unfold weight at hw
  simp only [step,dot_sub,dot_sub',dot_turn]
  rw [dot_comm t (basis i) (basis (i+1)),dot_turn]
  linarith only [hw]

theorem back_step (i : Fin 4) : step (i+3)=basis i-basis (i+3) := by
  unfold step
  rw [add_assoc,show (3:Fin 4)+1=0 from rfl,add_zero]

theorem next_step (i : Fin 4) : step (i+1+3)=step i := by
  rw [add_assoc,show (1:Fin 4)+3=0 from rfl,add_zero]

theorem g_diff (i : Fin 4) : t.gL i-t.gR i=2*t.dot (basis i) (t.k i) := by
  unfold gL gR
  rw [back_step,back,step,dot_sub,dot_mul,dot_sub]
  ring

theorem price_next (U : Point) :
    t.p U+t.I U-2*t.dot (step U.i) (t.T U)=t.right U := by
  rw [T,dot_sub',dot_mul',step,dot_sub t _ _ (basis U.i),dot_turn]
  have hg := t.g_diff U.i
  unfold p I b weight gR step
  unfold gR step at hg
  linarith only [hg]

theorem price_prev (U : Point) :
    t.p U-t.I U-2*t.dot (step (U.i+3)) (t.T U)=t.left U := by
  have hh : t.dot (step (U.i+3)) (basis U.i)=t.weight U.i := by
    rw [back_step,back,dot_sub,dot_mul,dot_turn,weight]
    ring
  rw [T,dot_sub',dot_mul',hh]
  change t.p U-t.I U-2*(t.gL U.i-U.z*t.weight U.i)=t.left U
  unfold p I b
  linarith only [t.g_diff U.i]

end Trial
end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.Trial.price_next
#print axioms KuramotoCore.Round12.SmallArc.Trial.price_prev
