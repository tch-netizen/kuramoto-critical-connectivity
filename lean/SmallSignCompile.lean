import SmallSignCoeff

namespace KuramotoCore.Round12.SmallSign

noncomputable section

abbrev Cs := List Coeff
def cv (x : ℝ) : Cs → ℝ
  | [] => 0
  | a::b => a.val+x*cv x b

def csAdd : Cs → Cs → Cs
  | [],l => l
  | a::l,[] => a::l
  | a::l,b::r => (a+b)::csAdd l r

def csNeg (l : Cs) := l.map (fun u=>-u)
def csMul (r : Cs) : Cs → Cs
  | [] => []
  | a::l => csAdd (r.map (fun v=>a*v)) (match l with | [] => [] | _::_ => 0::csMul r l)

def csTimes (f g : Cs) := csMul g f
def csPower (f : Cs) : ℕ → Cs
  | 0 => [1]
  | n+1 => csTimes f (csPower f n)

theorem cv_add (x : ℝ) (l r : Cs) : cv x (csAdd l r)=cv x l+cv x r := by
  induction l generalizing r with
  | nil => simp [csAdd,cv]
  | cons a l ih =>
    cases r
    · simp [csAdd,cv]
    · simp only [csAdd,cv,Coeff.val_add,ih]; ring

theorem cv_neg (x : ℝ) (l : Cs) : cv x (csNeg l)= -cv x l := by
  unfold csNeg
  induction l with
  | nil => simp [cv]
  | cons a l ih => simp only [List.map_cons,cv,Coeff.val_neg,ih]; ring

theorem cv_scale (x : ℝ) (a : Coeff) (r : Cs) :
    cv x (r.map fun b=>a*b)=a.val*cv x r := by
  induction r with
  | nil => simp [cv]
  | cons b r ih => simp only [List.map_cons,cv,Coeff.val_mul,ih]; ring

theorem cv_times (x : ℝ) (l r : Cs) : cv x (csTimes l r)=cv x l*cv x r := by
  unfold csTimes
  induction l with
  | nil => simp [csMul,cv]
  | cons a l ih =>
    cases l
    · simp [csMul,cv_add,cv_scale,cv]
    · simp only [csMul,cv_add,cv,cv_scale,ih,Coeff.val_num,Nat.cast_zero] at *
      rw [ih]
      ring

theorem cv_power (x : ℝ) (f : Cs) (n : ℕ) : cv x (csPower f n)=cv x f^n := by
  induction n with
  | zero => simp [csPower,cv]
  | succ n ih => rw [csPower,cv_times,ih,pow_succ']

def width : Coeff := Coeff.rat 20711 50000
def pList : Cs := [1,0,-(width*width)]
def qList : Cs := [1,0,width*width]
def gList : Cs := [1,8*width,-(width*width)]

theorem cv_p (x : ℝ) : cv x pList=denP x := by
  norm_num [cv,pList,width,denP]
  ring

theorem cv_q (x : ℝ) : cv x qList=denQ x := by
  norm_num [cv,qList,width,denQ]
  ring

theorem cv_g (x : ℝ) : cv x gList=denG x := by
  norm_num [cv,gList,width,denG]
  ring

def csMore (f b : Cs) (n : ℕ) := if n=0 then f else csTimes f (csPower b n)

theorem cv_more (x : ℝ) (f b : Cs) (n : ℕ) :
    cv x (csMore f b n)=cv x f*cv x b^n := by
  unfold csMore
  split
  · subst n; simp
  · rw [cv_times,cv_power]

structure Frac where
  num : Cs
  p : ℕ
  q : ℕ
  g : ℕ

def Frac.den (f : Frac) (x : ℝ) := denP x^f.p*denQ x^f.q*denG x^f.g
def Frac.more (f : Frac) (p q g : ℕ) :=
  csMore (csMore (csMore f.num pList (p-f.p)) qList (q-f.q)) gList (g-f.g)
def Frac.add (f h : Frac) : Frac :=
  let p := max f.p h.p
  let q := max f.q h.q
  let g := max f.g h.g
  ⟨csAdd (f.more p q g) (h.more p q g),p,q,g⟩
def Frac.neg (f : Frac) : Frac := ⟨csNeg f.num,f.p,f.q,f.g⟩
def Frac.mul (f h : Frac) : Frac :=
  ⟨csTimes f.num h.num,f.p+h.p,f.q+h.q,f.g+h.g⟩
def Frac.pow (f : Frac) (n : ℕ) : Frac :=
  ⟨csPower f.num n,f.p*n,f.q*n,f.g*n⟩

def compile : Poly Coeff → Frac
  | .var => ⟨[0,1],0,0,0⟩
  | .invP => ⟨[1],1,0,0⟩
  | .invQ => ⟨[1],0,1,0⟩
  | .invG => ⟨[1],0,0,1⟩
  | .num n => ⟨[OfNat.ofNat n],0,0,0⟩
  | .ofScalar u => ⟨[u],0,0,0⟩
  | .add f h => (compile f).add (compile h)
  | .sub f h => (compile f).add (compile h).neg
  | .mul f h => (compile f).mul (compile h)
  | .neg f => (compile f).neg
  | .pow f n => (compile f).pow n

def clear (f : Poly Coeff) := (compile f).more 4 1 4
def fits (f : Poly Coeff) : Bool :=
  let d := compile f
  decide (d.p≤4) && decide (d.q≤1) && decide (d.g≤4) && decide ((clear f).length≤21)

end

#print axioms Cs
#print axioms cv
#print axioms csAdd
#print axioms csNeg
#print axioms csMul
#print axioms csTimes
#print axioms csPower
#print axioms cv_add
#print axioms cv_neg
#print axioms cv_scale
#print axioms cv_times
#print axioms cv_power
#print axioms width
#print axioms pList
#print axioms qList
#print axioms gList
#print axioms cv_p
#print axioms cv_q
#print axioms cv_g
#print axioms csMore
#print axioms cv_more
#print axioms Frac
#print axioms Frac.den
#print axioms Frac.more
#print axioms Frac.add
#print axioms Frac.neg
#print axioms Frac.mul
#print axioms Frac.pow
#print axioms compile
#print axioms clear
#print axioms fits

end KuramotoCore.Round12.SmallSign
