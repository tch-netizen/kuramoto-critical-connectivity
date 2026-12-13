import ArcRadix

namespace KuramotoCore.Round12.SmallSign

/-- A univariate expression in x ∈ [0,1], including the three prescribed
positive reciprocal generators for the tangent chart. -/
inductive Poly (α : Type) where
  | var
  | invP
  | invQ
  | invG
  | num (n : ℕ)
  | ofScalar (a : α)
  | add (f g : Poly α)
  | sub (f g : Poly α)
  | mul (f g : Poly α)
  | neg (f : Poly α)
  | pow (f : Poly α) (n : ℕ)

abbrev Terms (α : Type) := List (α × Poly α × Poly α)

variable {α : Type}

instance (n : ℕ) : OfNat (Poly α) n := ⟨Poly.num n⟩
instance : Add (Poly α) := ⟨Poly.add⟩
instance : Sub (Poly α) := ⟨Poly.sub⟩
instance : Mul (Poly α) := ⟨Poly.mul⟩
instance : Neg (Poly α) := ⟨Poly.neg⟩
instance : Pow (Poly α) ℕ := ⟨Poly.pow⟩

noncomputable section

def denP (x : ℝ) := 1-(20711/50000*x)^2
def denQ (x : ℝ) := 1+(20711/50000*x)^2
def denG (x : ℝ) := 1+8*(20711/50000*x)-(20711/50000*x)^2

def Poly.eval (v : α→ℝ) (x : ℝ) : Poly α → ℝ
  | .var => x
  | .invP => 1/denP x
  | .invQ => 1/denQ x
  | .invG => 1/denG x
  | .num n => n
  | .ofScalar a => v a
  | .add p q => p.eval v x+q.eval v x
  | .sub p q => p.eval v x-q.eval v x
  | .mul p q => p.eval v x*q.eval v x
  | .neg p => -(p.eval v x)
  | .pow p n => p.eval v x^n

def evalTerms (v : α→ℝ) (x y : ℝ) (l : Terms α) :=
  (l.map (fun t=>v t.1*t.2.1.eval v x*t.2.2.eval v y)).sum

variable (v : α→ℝ) (x y : ℝ) (p q : Poly α)

@[simp] theorem Poly.eval_var : Poly.eval v x .var=x := rfl
@[simp] theorem Poly.eval_invP : Poly.eval v x .invP=1/denP x := rfl
@[simp] theorem Poly.eval_invQ : Poly.eval v x .invQ=1/denQ x := rfl
@[simp] theorem Poly.eval_invG : Poly.eval v x .invG=1/denG x := rfl
@[simp] theorem Poly.eval_num (n : ℕ) :
    Poly.eval v x (no_index (OfNat.ofNat n : Poly α))=(n:ℝ) := rfl
@[simp] theorem Poly.eval_ofScalar (a : α) : Poly.eval v x (.ofScalar a)=v a := rfl
@[simp] theorem Poly.eval_add : (p+q).eval v x=p.eval v x+q.eval v x := rfl
@[simp] theorem Poly.eval_sub : (p-q).eval v x=p.eval v x-q.eval v x := rfl
@[simp] theorem Poly.eval_mul : (p*q).eval v x=p.eval v x*q.eval v x := rfl
@[simp] theorem Poly.eval_neg : (-p).eval v x= -(p.eval v x) := rfl
@[simp] theorem Poly.eval_pow (n : ℕ) : (p^n).eval v x=p.eval v x^n := rfl

@[simp] theorem evalTerms_nil : evalTerms v x y []=0 := rfl

@[simp] theorem evalTerms_cons (a : α) (l : Terms α) :
    evalTerms v x y ((a,p,q)::l)=v a*p.eval v x*q.eval v y+evalTerms v x y l := rfl

@[simp] theorem evalTerms_append (l r : Terms α) :
    evalTerms v x y (l++r)=evalTerms v x y l+evalTerms v x y r := by
  simp only [evalTerms,List.map_append,List.sum_append]

end

#print axioms Poly
#print axioms Terms
#print axioms denP
#print axioms denQ
#print axioms denG
#print axioms Poly.eval
#print axioms evalTerms
#print axioms Poly.eval_var
#print axioms Poly.eval_invP
#print axioms Poly.eval_invQ
#print axioms Poly.eval_invG
#print axioms Poly.eval_num
#print axioms Poly.eval_ofScalar
#print axioms Poly.eval_add
#print axioms Poly.eval_sub
#print axioms Poly.eval_mul
#print axioms Poly.eval_neg
#print axioms Poly.eval_pow
#print axioms evalTerms_nil
#print axioms evalTerms_cons
#print axioms evalTerms_append

end KuramotoCore.Round12.SmallSign
