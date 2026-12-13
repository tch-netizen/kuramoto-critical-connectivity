import HullTrig

noncomputable section
namespace KuramotoCore.Round12.Hull
open Real Arc.Digits

def Point.small (t : Point) : Fin 10 → E :=
  ![(t.harm 1).1*t.d^4,(t.harm 1).2*t.d^4,(t.harm 2).1*t.d^3,(t.harm 2).2*t.d^3,(t.harm 3).1*t.d^2,(t.harm 3).2*t.d^2,(t.harm 4).1*t.d^1,(t.harm 4).2*t.d^1,(t.harm 5).1,(t.harm 5).2]
def Point.full (t : Point) : Fin 11 → E :=
  ![t.d^5,(t.harm 1).1*t.d^4,(t.harm 1).2*t.d^4,(t.harm 2).1*t.d^3,(t.harm 2).2*t.d^3,(t.harm 3).1*t.d^2,(t.harm 3).2*t.d^2,(t.harm 4).1*t.d^1,(t.harm 4).2*t.d^1,(t.harm 5).1,(t.harm 5).2]
def Point.pick (t : Point) : Fin 6 → E :=
  ![t.d^4,t.c*t.d^3,t.s*t.d^3,(t.harm 2).1*t.d^2,(t.harm 4).1,(t.harm 4).2]

def bil {n : ℕ} (A : Fin n → Fin n → ℤ) (v w : Fin n → E) :=
  edot v (fun i=>edot (fun j=>zi (A i j)) w)

def ej (p : Price) (t : Point) (j : Fin 6) := edot t.vec (fun i=>zi (p.F i j))
def ea (p : Price) (t : Point) := edot t.vec (fun i=>zi (p.a i))
def eb (p : Price) (t : Point) := zi p.h*(t.harm 4).2*t.d^7+
  4*(t.harm 2).2^2*edot t.vec (fun i=>zi (p.H i))

def cross (t q : Point) : E :=
  (t.harm 2).1*(q.harm 2).1+(t.harm 2).2*(q.harm 2).2

def dev (t q : Point) (i : Fin 10) : E :=
  t.small i*q.d^5-q.small i*t.d^5

def ep (p : Price) (t q : Point) : E :=
  (t.harm 2).2^2 * edot (ej p t) q.pick * t.d*q.d^8 +
  (q.harm 2).2^2 * edot (ej p q) t.pick * q.d*t.d^8 -
  2*(t.harm 2).2*(q.harm 2).2*
    (bil p.M t.full q.full-zi p.s*cross t q*t.d^3*q.d^3)*t.d^5*q.d^5

def ek (p : Price) (t q : Point) : E :=
  4*((t.harm 2).2^2*ea p t*t.d*q.d^12+(q.harm 2).2^2*ea p q*q.d*t.d^12)+
  (t.s*q.c-t.c*q.s)*(eb p t*q.d^11-eb p q*t.d^11)+
  4*(t.c*q.c+t.s*q.s)*bil p.f (dev t q) (dev t q)*t.d*q.d

def ef (p : Price) (gap : Bool) (i j : Fin 4) (u v w z : E) : E :=
  let t := ray i u v
  let q := ray j w z
  if gap then 4*ep p t q-ek p t q else ep p t q

end KuramotoCore.Round12.Hull
end
