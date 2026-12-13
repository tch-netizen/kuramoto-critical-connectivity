import QuarticNormalize
import QuarticPositive

open scoped BigOperators
noncomputable section
namespace KuramotoCore.Round12.Quartic
open Projective

variable {n : ℕ}

abbrev Weight (n : ℕ) := Fin n → Fin n → ℝ
abbrev Four (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

def integrate (W : Weight n) (F : Four n) : ℝ :=
  av fun x=>av fun y=>W x y*(av fun z=>av (F x y z))

theorem int_congr (W : Weight n) {F H : Four n} (h : ∀x y z w,F x y z w=H x y z w) :
    integrate W F=integrate W H :=
  congrArg (integrate W) (funext fun x=>funext fun y=>funext fun z=>funext (h x y z))

theorem int_add (W : Weight n) (F H : Four n) :
    integrate W F+integrate W H=integrate W (fun x y z w=>F x y z w+H x y z w) := by
  simp only [integrate,av_add,mul_add]

theorem int_sub (W : Weight n) (F H : Four n) :
    integrate W F-integrate W H=integrate W (fun x y z w=>F x y z w-H x y z w) := by
  simp only [integrate,av_sub,mul_sub]

theorem int_mul (W : Weight n) (c : ℝ) (F : Four n) :
    c*integrate W F=integrate W (fun x y z w=>c*F x y z w) := by
  simp only [integrate,← av_mul]
  refine av_congr (fun x=>av_congr (fun y=>av_congr (fun z=>av_congr (fun w=>?_))))
  ring

theorem int_flip (W : Weight n) (hs : ∀x y,W x y=W y x) (F : Four n) :
    integrate W F=integrate W (fun x y z w=>F y x z w) := by
  unfold integrate
  rw [av_comm]
  refine av_congr fun x=>av_congr fun y=>?_
  rw [hs y x]

def center (θ : Phase n) (x y : Fin n) : ℝ := (θ x+θ y)/2
def half (θ : Phase n) (x y : Fin n) : ℝ := (θ x-θ y)/2
def point (θ : Phase n) (i : ℤ) (x y z : Fin n) : ℝ := i*(center θ x y-θ z)

def wave (θ : Phase n) (i j f : ℤ) : Four n := fun x y z w=>
  Real.cos (point θ i x y z-point θ j x y w+f*half θ x y)

def angular (W : Weight n) (θ : Phase n) (i j f : ℤ) : ℝ :=
  integrate W (wave θ i j f)

theorem angular_sub_weight (W V : Weight n) (θ : Phase n) (i j f : ℤ) :
    angular (fun x y=>W x y-V x y) θ i j f=angular W θ i j f-angular V θ i j f := by
  simp only [angular,integrate,sub_mul,av_sub]

theorem angular_mul_weight (W : Weight n) (θ : Phase n) (i j f : ℤ) (c : ℝ) :
    angular (fun x y=>c*W x y) θ i j f=c*angular W θ i j f := by
  simp only [angular,integrate,mul_assoc,av_mul]

theorem moment_angular (G : Graph n) (θ : Phase n) (e : Bool) (i j f : ℤ) :
    moment G θ e i j f=angular (wt G e) θ i j f := moment_formula G θ e i j f

theorem angular_cos (W : Weight n) (hs : ∀x y,W x y=W y x)
    (θ : Phase n) (i j f : ℤ) :
    angular W θ i j f=integrate W (fun x y z w=>
      Real.cos (point θ i x y z-point θ j x y w)*Real.cos (f*half θ x y)) := by
  apply mul_left_cancel₀ (show (2:ℝ)≠0 by norm_num)
  rw [two_mul,angular,int_flip W hs (wave θ i j f),← int_flip W hs (wave θ i j f)]
  conv_lhs => rhs; rw [int_flip W hs]
  rw [int_add,int_mul]
  apply int_congr
  intro x y z w
  have he : center θ y x=center θ x y := by simp [center,add_comm]
  have ht : half θ y x= -half θ x y := by unfold half; ring
  simp only [wave,point,he,ht,mul_neg,← sub_eq_add_neg,Real.cos_add,Real.cos_sub]
  ring

def osc (s : Bool) (x : ℝ) := if s then Real.cos x else Real.sin x
def pol (s : Bool) : ℝ := if s then 1 else -1

theorem osc_pair (s : Bool) (x y : ℝ) :
    Real.cos (x-y)+pol s*Real.cos (x+y)=2*osc s x*osc s y := by
  cases s <;> simp only [pol,osc,Real.cos_sub,Real.cos_add,Bool.false_eq_true,↓reduceIte] <;> ring

end KuramotoCore.Round12.Quartic
end

#print axioms KuramotoCore.Round12.Quartic.angular_cos
