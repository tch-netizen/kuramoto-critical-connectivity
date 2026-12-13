import SmallArcStatic

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Arc
open Current (Four)

def edge (a : Fin 4) (P Q : Point) := mark P.i a*mark Q.i (a+1)
def lack (a : Fin 4) (P Q : Point) := edge a P Q*(1-inner P Q)
def direct (a e : Fin 4) (P Q : Point) :=
  mark P.i a*mark Q.i a+lack a P Q+lack (a+3) P Q+2*(edge e P Q-lack e P Q)

theorem mark_self (a : Fin 4) : mark a a=1 := if_pos rfl

theorem mark_diag (i j a : Fin 4) :
    mark i a*mark j a=mark (j-i) 0*mark i a := by
  by_cases h : i=a
  · subst i
    simp only [mark,sub_eq_zero,ite_true,one_mul,mul_one]
  · simp [mark,h]

theorem mark_edge (i j a : Fin 4) :
    mark i a*mark j (a+1)=mark (j-i) 1*mark i a := by
  by_cases h : i=a
  · subst i
    simp only [mark,sub_eq_iff_eq_add',ite_true,one_mul,mul_one]
  · simp [mark,h]

theorem mark_prev (i j a : Fin 4) :
    mark i (a+3)*mark j (a+3+1)=mark (j-i) 1*mark j a := by
  rw [add_assoc a,show (3:Fin 4)+1=0 from rfl,add_zero]
  by_cases h : j=a
  · subst j
    have hiff : i=a+3 ↔ a-i=1 := by
      rw [sub_eq_iff_eq_add']
      constructor
      · rintro rfl
        rw [add_assoc,show (3:Fin 4)+1=0 from rfl,add_zero]
      · intro h
        rw [h,add_assoc,show (1:Fin 4)+3=0 from rfl,add_zero]
    simp only [mark,hiff,ite_true]
  · simp [mark,h]

theorem direct_eq (a e : Fin 4) (P Q : Point) :
    direct a e P Q=mark (Q.i-P.i) 0*mark P.i a+2*mark (Q.i-P.i) 1*arcK a e P Q := by
  unfold direct lack edge
  rw [mark_diag,mark_prev,mark_edge,mark_edge]
  unfold arcK level
  ring

theorem direct_same (a e : Fin 4) {P Q : Point} (h : Q.i-P.i=0) :
    direct a e P Q=mark P.i a := by
  rw [direct_eq,h]
  change 1*mark P.i a+2*0*_=_
  ring

theorem direct_next (a e : Fin 4) {P Q : Point} (h : Q.i-P.i=1) :
    direct a e P Q=2*arcK a e P Q := by
  rw [direct_eq,h]
  change 0*mark P.i a+2*1*_=_
  ring

theorem direct_opp (a e : Fin 4) {P Q : Point} (h : Q.i-P.i=2) :
    direct a e P Q=0 := by
  rw [direct_eq,h]
  change 0*mark P.i a+2*0*_=_
  ring

theorem direct_back (a e : Fin 4) {P Q : Point} (h : Q.i-P.i=3) :
    direct a e P Q=0 := by
  rw [direct_eq,h]
  change 0*mark P.i a+2*0*_=_
  ring

theorem static_direct (a e : Fin 4) (P Q : Point) :
    ideal P Q*staticK a e P Q=(direct a e P Q+direct a e Q P)/2 := by
  unfold ideal
  generalize hr : Q.i-P.i=r
  fin_cases r
  · have hh : P.i-Q.i=0 := by rw [←neg_sub,hr]; rfl
    rw [direct_same a e hr,direct_same a e hh,static_same a e hr,sub_eq_zero.mp hr]
    change 1*_=_
    ring
  · have hh : P.i-Q.i=3 := by rw [←neg_sub,hr]; rfl
    rw [direct_next a e hr,direct_back a e hh,static_next a e hr]
    change 1*_=_
    ring
  · have hh : P.i-Q.i=2 := by rw [←neg_sub,hr]; rfl
    rw [direct_opp a e hr,direct_opp a e hh]
    change 0*_=_
    ring
  · have hh : P.i-Q.i=1 := by rw [←neg_sub,hr]; rfl
    rw [direct_back a e hr,direct_next a e hh,static_swap,static_next a e hh]
    change 1*_=_
    ring

def loss (m t s : Four) (i : Fin 4) :=
  m i*t (i+1)+t i*m (i+1)-t i*t (i+1)-s i*s (i+1)

def F (a e : Fin 4) (m : Four) := m e*m (e+1)-m a*(L-m a)/2

def flow (a e : Fin 4) (m t s : Four) :=
  (loss m t s a+loss m t s (a+3))/2-loss m t s e

theorem lack_eq (a : Fin 4) {P Q : Point} (hp : P.Valid) (hq : Q.Valid) :
    lack a P Q=mark P.i a*(mark Q.i (a+1)*(Q.D*Q.N))+
      mark P.i a*(P.D*P.N)*mark Q.i (a+1)-
      mark P.i a*(P.D*P.N)*(mark Q.i (a+1)*(Q.D*Q.N))-
      mark P.i a*P.x*(mark Q.i (a+1)*Q.x) := by
  rw [hp.DN,hq.DN]
  unfold lack edge inner
  ring

variable {n : ℕ} {P : Fin n → Point}

theorem lack_avg (h : Aligned P) (a : Fin 4) :
    pairInt (fun i j=>lack a (P i) (P j))=loss (boxesOf P) (lossM P) (sineM P) a := by
  simp only [lack_eq a (h.valid _) (h.valid _),pair_sub,pair_add,pair_sep]
  rfl

theorem static_avg (h : Aligned P) (a e : Fin 4) :
    pairInt (fun i j=>ideal (P i) (P j)*staticK a e (P i) (P j)) =
      L*boxesOf P a+2*(F a e (boxesOf P)+flow a e (boxesOf P) (lossM P) (sineM P)) := by
  simp only [static_direct,pair_div,pair_add]
  rw [pair_rev (fun i j=>direct a e (P i) (P j))]
  rw [show ∀x : ℝ,(x+x)/2=x by intro x; ring]
  simp only [direct,pair_add,pair_mul,pair_sub,lack_avg h,edge,pair_sep]
  unfold boxesOf flow F
  ring

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.static_avg
