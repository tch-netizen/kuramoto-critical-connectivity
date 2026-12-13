import CurrentOffer

noncomputable section
namespace KuramotoCore.Round12.Current
open Real Hull Arc.Digits

def mark (k : Fin 4) : Fin 4 → E :=
  ![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]] k

def vec6 (t : Point) (i : Fin 6) := t.small (i.castLE (by decide))
def vec7 (t : Point) (i : Fin 7) := t.full (i.castLE (by decide))

def delta6 (t q : Point) (i : Fin 6) := vec6 t i*q.d^5-vec6 q i*t.d^5

def ev (z : Fin 15 → ℤ) (t : Point) := edot t.vec (fun i=>zi (z i))

def degree (p : Offer) (k : Fin 4) (t : Point) :=
  2*zi p.S*mark k 0*t.d^11+2*(t.harm 2).2^2*ev (p.A k) t

def torque (p : Offer) (k : Fin 4) (t : Point) :=
  2*zi p.S*(mark k 0+2*mark k 3)*t.d^11+zi p.h*(t.harm 4).2*t.d^7+
    4*(t.harm 2).2^2*ev (p.H k) t

def qrow (p : Offer) (k : Fin 4) (t : Point) (l : Fin 4) := ev (p.Q k l) t

def base (k l : Fin 4) := mark k 0*mark l 0+mark k 2*mark l 3+mark k 3*mark l 2

def face (p : Offer) (k l : Fin 4) (t : Point) :=
  (t.harm 2).2^2*edot (qrow p k t) (mark l)*t.d

def free (p : Offer) (t : Point) := (t.harm 2).2*ev p.Z t*t.d^3

def totalP (p : Offer) (k l : Fin 4) (t q : Point) :=
  2*(2*zi p.S*base k l*t.d^12*q.d^12+
    face p k l t*q.d^12+face p l k q*t.d^12+
    ((t.harm 4).2*t.d^8*free p q+free p t*(q.harm 4).2*q.d^8)-
    (t.harm 2).2*(q.harm 2).2*bil p.M (vec7 t) (vec7 q)*t.d^5*q.d^5)

def totalK (p : Offer) (k l : Fin 4) (t q : Point) :=
  degree p k t*t.d*q.d^12+degree p l q*q.d*t.d^12+
    (t.s*q.c-t.c*q.s)*(torque p k t*q.d^11-torque p l q*t.d^11)+
    (t.c*q.c+t.s*q.s)*bil p.G (delta6 t q) (delta6 t q)*t.d*q.d

variable {t q : Point} {X Y x y L N : ℝ}

theorem mark_eq (k i : Fin 4) : E.val X Y (mark k i)=label k i := by
  fin_cases k <;> fin_cases i <;> norm_num [mark,label]

theorem vec6_eq (ht : Rep t X Y x L) : ∀i,E.val X Y (vec6 t i)=L^5*small x i := by
  intro i
  unfold vec6
  rw [rep_small ht]
  fin_cases i <;> rfl

theorem vec7_eq (ht : Rep t X Y x L) : ∀i,E.val X Y (vec7 t i)=L^5*full x i := by
  intro i
  unfold vec7
  rw [rep_full ht]
  fin_cases i <;> rfl

theorem delta6_eq (ht : Rep t X Y x L) (hq : Rep q X Y y N) :
    ∀i,E.val X Y (delta6 t q i)=(L^5*N^5)*(small x-small y) i := by
  intro i
  simp only [delta6,E.val_sub,E.val_mul,E.val_pow,ht.1,hq.1,vec6_eq ht,vec6_eq hq,Pi.sub_apply]
  ring

theorem ev_eq (ht : Rep t X Y x L) (z : Fin 15 → ℤ) :
    E.val X Y (ev z t)=L^7*eval z x := rep_dot z ht

theorem degree_eq (p : Offer) (k : Fin 4) (ht : Rep t X Y x L) :
    E.val X Y (degree p k t)=L^11*p.w k x := by
  simp only [degree,E.val_add,E.val_mul,E.val_pow,E.val_num,mark_eq,ht.1,rep_s2 ht,
    ev_eq ht,val_zi,Offer.w]
  norm_num
  ring

theorem torque_eq (p : Offer) (k : Fin 4) (ht : Rep t X Y x L) :
    E.val X Y (torque p k t)=L^11*p.J k x := by
  simp only [torque,E.val_add,E.val_mul,E.val_pow,E.val_num,mark_eq,ht.1,rep_s2 ht,rep_s4 ht,
    ev_eq ht,val_zi,Offer.J]
  norm_num
  ring

theorem face_eq (p : Offer) (k l : Fin 4) (ht : Rep t X Y x L) :
    E.val X Y (face p k l t)=L^12*(sin (2*x)^2*dotProduct (p.q k x) (label l)) := by
  have he : ∀j,E.val X Y (qrow p k t j)=L^7*p.q k x j := fun j=>ev_eq ht (p.Q k j)
  have hl : ∀j,E.val X Y (mark l j)=1*label l j := by simp [mark_eq]
  rw [face,E.val_mul,E.val_mul,E.val_pow,edot_scaled he hl,rep_s2 ht,ht.1]
  ring

theorem totalP_eq (p : Offer) (k l : Fin 4) (ht : Rep t X Y x L) (hq : Rep q X Y y N) :
    E.val X Y (totalP p k l t q)=L^12*N^12*p.P k l x y := by
  simp only [totalP,base,free,E.val_add,E.val_sub,E.val_mul,E.val_pow,E.val_num,
    ht.1,hq.1,val_zi,mark_eq,face_eq p k l ht,face_eq p l k hq,rep_s2 ht,rep_s2 hq,
    rep_s4 ht,rep_s4 hq,ev_eq ht,ev_eq hq,
    bil_scaled p.M (vec7_eq ht) (vec7_eq hq),Offer.P,Offer.z]
  norm_num
  ring

theorem totalK_eq (p : Offer) (k l : Fin 4) (ht : Rep t X Y x L) (hq : Rep q X Y y N) :
    E.val X Y (totalK p k l t q)=L^12*N^12*p.K k l x y := by
  simp only [totalK,E.val_add,E.val_sub,E.val_mul,E.val_pow,ht.1,hq.1,ht.2.1,ht.2.2,hq.2.1,hq.2.2,
    degree_eq p k ht,degree_eq p l hq,torque_eq p k ht,torque_eq p l hq,
    bil_scaled p.G (delta6_eq ht hq) (delta6_eq ht hq),Offer.K,cos_sub,sin_sub]
  ring

end KuramotoCore.Round12.Current
end

#print axioms KuramotoCore.Round12.Current.totalP_eq
#print axioms KuramotoCore.Round12.Current.totalK_eq
