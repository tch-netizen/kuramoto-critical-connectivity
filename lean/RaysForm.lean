import RaysSparse

noncomputable section
namespace KuramotoCore.Round12.Rays
open SectorTrial hiding E
open Current Hull Arc.Digits

structure Raw where
  W : Fin 8 → Fin 4 → Fin 7 → ℤ
  G : Fin 15 → Fin 15 → ℤ
  Q : Fin 16 → Fin 16 → ℤ
  c : ℕ
  a : Fin 4 → ℤ
  b : Fin 4 → ℤ
  P : Fin 4 → Fin 4 → ℤ

def idx (k : Fin 4) : Fin 7 := ⟨k.val+2,by omega⟩

def Raw.sheet (p : Raw) : Sheet where
  R h j := ⟨p.W h j 0,fun k=>p.W h j (idx k),p.W h j 6⟩
  T h j := p.W h j 1
  G := castEntries p.G
  Q := castEntries p.Q
  c := p.c/100000000
  a k := p.a k
  b k := p.b k
  P := castEntries p.P

def t (u : E) := 1+u^2
def c (u : E) := 1-u^2
def s (u : E) := 2*u
def den (u : E) := c u+2*s u
def num (u : E) := 3*s u
def eps (i : Side) : E := if i.2 then 0-1 else 1
def sn (i : Side) (u : E) := eps i*s u
def ucs (i : Side) (u : E) := sn i u*c u
def dust (u : E) := (s u*c u)^2
def b (u : E) := t u^8*den u^3
def big (u : E) := t u*b u
def db (u : E) := dust u*t u^5*den u^3

def cosN (i : Side) (u : E) := ![c u,0-sn i u,0-c u,sn i u] i.1
def sinN (i : Side) (u : E) := ![sn i u,c u,0-sn i u,0-c u] i.1

def fN (i : Side) (u : E) : Fin 4 → E :=
  ![if i.1.val=0 then 0 else t u^4,ucs i u*t u^2,s u^2*t u^2,eps i*dust u]

def vN (i : Side) (u : E) : Fin 3 → E :=
  ![ucs i u*(c u^2-s u^2)*t u^5*den u^3,db u,eps i*dust u*num u*t u^5*den u^2]

def beta (u : E) : Fin 4 → E :=
  let h := den u-num u
  ![h^3,3*num u*h^2,3*num u^2*h,num u^3]

def col (p : Raw) (i : Side) (u : E) (k : Fin 7) :=
  edot (beta u) (fun a=>zi (p.W (slot8 i) a k))

def dyn (p : Raw) (i : Side) (u : E) (k : Fin 7) :=
  dust u*t u^5*col p i u k

def turn (p : Raw) (i : Side) (u : E) :=
  zi (p.G 0 0)*ucs i u*t u^6*den u^3+dust u*t u^4*col p i u 1

def gg (p : Raw) (i j : Side) (u v : E) :=
  bil (minor p.G (fi i) (fi j)) (fN i u) (fN j v)

def qq (p : Raw) (i j : Side) (u v : E) :=
  bil (minor p.Q (vi i) (vi j)) (vN i u) (vN j v)

def dist (p : Raw) (i j : Side) (u v : E) :=
  gg p i i u u*den u^3*b v+gg p j j v v*den v^3*b u-
    2*gg p i j u v*(t u^4*den u^3)*(t v^4*den v^3)

def pressure (p : Raw) (i j : Side) (u v : E) :=
  800000000*(dyn p i u (idx j.1)*big v+dyn p j v (idx i.1)*big u-
    2*qq p i j u v+dyn p i u 6*db v+dyn p j v 6*db u)+
    E.lit p.c*zi (p.P i.1 j.1)*big u*big v

def wc (p : Raw) (i : Side) (u : E) :=
  800000000*dyn p i u 0+E.lit p.c*zi (p.a i.1)*big u

def tc (p : Raw) (i : Side) (u : E) :=
  800000000*turn p i u+E.lit p.c*zi (p.b i.1)*b u

def cost (p : Raw) (i j : Side) (u v : E) :=
  wc p i u*big v+wc p j v*big u+
    (sinN i u*cosN j v-cosN i u*sinN j v)*(tc p i u*b v-tc p j v*b u)+
    800000000*(cosN i u*cosN j v+sinN i u*sinN j v)*dist p i j u v

def form (p : Raw) (gap : Bool) (i j : Side) : E :=
  if gap then pressure p i j E.x E.y-cost p i j E.x E.y else pressure p i j E.x E.y

theorem form_false (p : Raw) (i j : Side) :
    form p false i j=pressure p i j E.x E.y := rfl

end KuramotoCore.Round12.Rays
end

#print axioms KuramotoCore.Round12.Rays.form_false
