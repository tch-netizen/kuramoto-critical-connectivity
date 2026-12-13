import SmallArcMoments

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Arc

def inner (P Q : Point) := P.u*Q.u+P.x*Q.x
def outer (P Q : Point) := P.x*Q.u-P.u*Q.x
def cosPair (P Q : Point) := C (Q.i-P.i)*inner P Q+S (Q.i-P.i)*outer P Q
def sinPair (P Q : Point) := C (Q.i-P.i)*outer P Q-S (Q.i-P.i)*inner P Q

theorem inner_swap (P Q : Point) : inner P Q=inner Q P := by unfold inner; ring

theorem outer_swap (P Q : Point) : outer P Q= -outer Q P := by unfold outer; ring

theorem cos_swap (P Q : Point) : cosPair P Q=cosPair Q P := by
  unfold cosPair
  rw [←neg_sub Q.i P.i,C_neg,S_neg,inner_swap,outer_swap]
  ring

theorem sin_swap (P Q : Point) : sinPair P Q= -sinPair Q P := by
  unfold sinPair
  rw [←neg_sub Q.i P.i,C_neg,S_neg,inner_swap,outer_swap]
  ring

theorem inner_bounds {P Q : Point} (hp : P.Valid) (hq : Q.Valid) :
    0 ≤ inner P Q ∧ inner P Q≤1 := by
  have he := mul_le_mul hp.sector hq.sector (abs_nonneg _) hp.pos.le
  rw [←abs_mul] at he
  unfold inner
  exact ⟨by linarith only [he,neg_le_abs (P.x*Q.x)],by
    linarith only [hp.circ,hq.circ,sq_nonneg (P.x-Q.x),sq_nonneg (P.u-Q.u)]⟩

theorem outer_abs {P Q : Point} (hp : P.Valid) (hq : Q.Valid) :
    |outer P Q|≤1 := by
  unfold outer
  exact abs_le.mpr ⟨by linarith only [hp.circ,hq.circ,sq_nonneg (P.x+Q.u),sq_nonneg (P.u-Q.x)],
    by linarith only [hp.circ,hq.circ,sq_nonneg (P.x-Q.u),sq_nonneg (P.u+Q.x)]⟩

def level (a i : Fin 4) := mark i a/2
def drop (a e i : Fin 4) := level a i+level a (i+1)-mark i e
def bias (a e i : Fin 4) :=
  (3*drop a e i+2*drop a e (i+1)+drop a e (i+2))/4

theorem level_nonneg (a i : Fin 4) : 0≤level a i :=
  div_nonneg (mark_nonneg _ _) (by norm_num)

theorem mark_four (i a : Fin 4) :
    mark i a+mark (i+1) a+mark (i+2) a+mark (i+3) a=1 := by
  have h : ∑j,mark j a=1 := by simp [mark]
  rw [←Equiv.sum_comp (Equiv.addLeft i),Fin.sum_univ_four] at h
  simpa only [Equiv.coe_addLeft,add_zero] using h

theorem bias_jump (a e i : Fin 4) : bias a e i-bias a e (i+1)=drop a e i := by
  have h1 : i+1+1=i+2 := by rw [add_assoc]; rfl
  have h2 : i+1+2=i+3 := by rw [add_assoc]; rfl
  have h3 : i+2+1=i+3 := by rw [add_assoc]; rfl
  have h4 : i+3+1=i := by rw [add_assoc,show (3:Fin 4)+1=0 from rfl,add_zero]
  simp only [bias,drop,level,h1,h2,h3,h4]
  linarith only [mark_four i a,mark_four i e]

theorem bias_half (a e i : Fin 4) : |bias a e i-bias a e (i+2)|≤1 := by
  have he : i+1+1=i+2 := by rw [add_assoc]; rfl
  have h := bias_jump a e i
  have h' := bias_jump a e (i+1)
  simp only [drop,level,he] at h h'
  apply abs_le.mpr
  constructor
  · linarith only [h,h',mark_four i e,mark_nonneg (i+2) e,mark_nonneg (i+3) e,
      mark_nonneg i a,mark_nonneg (i+1) a,mark_nonneg (i+2) a]
  · linarith only [h,h',mark_four i a,mark_nonneg (i+3) a,mark_nonneg i e,
      mark_nonneg (i+1) e,mark_nonneg i a,mark_nonneg (i+2) a]

def staticK (a e : Fin 4) (P Q : Point) :=
  level a P.i+level a Q.i+sinPair P Q*(bias a e P.i-bias a e Q.i)

def arcK (a e : Fin 4) (P Q : Point) :=
  (level a P.i+level a Q.i)*(1-inner P Q)+mark P.i e*inner P Q

theorem static_swap (a e : Fin 4) (P Q : Point) : staticK a e P Q=staticK a e Q P := by
  unfold staticK
  rw [sin_swap]
  ring

theorem arcK_nonneg (a e : Fin 4) {P Q : Point} (hp : P.Valid) (hq : Q.Valid) :
    0≤arcK a e P Q :=
  add_nonneg (mul_nonneg (add_nonneg (level_nonneg _ _) (level_nonneg _ _))
    (sub_nonneg.mpr (inner_bounds hp hq).2)) (mul_nonneg (mark_nonneg _ _) (inner_bounds hp hq).1)

theorem static_same (a e : Fin 4) {P Q : Point} (h : Q.i-P.i=0) :
    staticK a e P Q=mark P.i a := by
  unfold staticK level
  rw [sub_eq_zero.mp h]
  ring

theorem static_next (a e : Fin 4) {P Q : Point} (h : Q.i-P.i=1) :
    staticK a e P Q=arcK a e P Q := by
  have hh : Q.i=P.i+1 := by rw [add_comm,←h,sub_add_cancel]
  unfold staticK arcK sinPair
  rw [h,hh,bias_jump]
  change _+_+(0*_ -1*_)*_=_
  unfold drop
  ring

theorem static_pos (a e : Fin 4) {P Q : Point} (hp : P.Valid) (hq : Q.Valid)
    (h : Q.i-P.i≠2) : 0≤staticK a e P Q := by
  generalize hr : Q.i-P.i=r
  fin_cases r
  · rw [static_same a e hr]; exact mark_nonneg _ _
  · rw [static_next a e hr]; exact arcK_nonneg a e hp hq
  · exact False.elim (h hr)
  · have hh : P.i-Q.i=1 := by rw [←neg_sub,hr]; rfl
    rw [static_swap,static_next a e hh]
    exact arcK_nonneg a e hq hp

theorem static_opp (a e : Fin 4) {P Q : Point} (hp : P.Valid) (hq : Q.Valid)
    (h : Q.i-P.i=2) : staticK a e P Q≤2 := by
  have hh : Q.i=P.i+2 := by rw [add_comm,←h,sub_add_cancel]
  have h1 : |sinPair P Q|≤1 := by
    unfold sinPair
    rw [h]
    change |-1*outer P Q-0*inner P Q|≤1
    simpa only [neg_one_mul,zero_mul,sub_zero,abs_neg] using outer_abs hp hq
  have h2 : |bias a e P.i-bias a e Q.i|≤1 := by rw [hh]; exact bias_half _ _ _
  have h3 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
  rw [←abs_mul,one_mul] at h3
  have h4 (i : Fin 4) : level a i≤1/2 := by unfold level mark; split <;> norm_num
  unfold staticK
  linarith only [h4 P.i,h4 Q.i,(abs_le.mp h3).2]

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.static_pos
#print axioms KuramotoCore.Round12.SmallArc.static_opp
