import QuarticAngular

open scoped BigOperators
noncomputable section
namespace KuramotoCore.Round12.Quartic
open Projective

variable {n : ℕ}

def arg (θ : Phase n) (h i : ℤ) (x z : Fin n) : ℝ := i*(θ x-θ z)+h*θ x
def spin (θ : Phase n) (h : ℤ) (s : Bool) (i : ℤ) (x : Fin n) : ℝ :=
  av fun z=>osc s (arg θ h i x z)
def corr (θ : Phase n) (h i j : ℤ) (x y : Fin n) : ℝ :=
  spin θ h true i x*spin θ h true j y+spin θ h false i x*spin θ h false j y

theorem corr_eq (θ : Phase n) (h i j : ℤ) (x y : Fin n) :
    av (fun z=>av (fun w=>Real.cos (arg θ h i x z-arg θ h j y w)))=corr θ h i j x y := by
  simp only [Real.cos_sub,av_add,av_prod,corr,spin,osc,Bool.false_eq_true,↓reduceIte]

theorem wave_product (θ : Phase n) (h i j : ℤ) (x y z w : Fin n) :
    wave θ i j (i+j+2*h) x y z w=Real.cos (arg θ h i x z-arg θ h j y w) := by
  unfold wave point center half arg
  push_cast
  congr 1
  ring

theorem wave_self (θ : Phase n) (h i j : ℤ) (x y z w : Fin n) :
    wave θ i j (i-j) x y z w=Real.cos (arg θ h i x z-arg θ h j x w) := by
  unfold wave point center half arg
  push_cast
  congr 1
  ring

theorem angular_product (W : Weight n) (θ : Phase n) (h i j : ℤ) :
    angular W θ i j (i+j+2*h)=av (fun x=>av fun y=>W x y*corr θ h i j x y) := by
  unfold angular integrate
  refine av_congr (fun x=>av_congr (fun y=>?_))
  rw [← corr_eq]
  exact congrArg (W x y * ·) (av_congr (fun z=>av_congr (wave_product θ h i j x y z)))

theorem angular_self (W : Weight n) (θ : Phase n) (h i j : ℤ) :
    angular W θ i j (i-j)=av (fun x=>av fun y=>W x y*corr θ h i j x x) := by
  unfold angular integrate
  refine av_congr (fun x=>av_congr (fun y=>?_))
  rw [← corr_eq]
  exact congrArg (W x y * ·) (av_congr (fun z=>av_congr (wave_self θ h i j x y z)))

theorem moment_product (G : Graph n) (θ : Phase n) (h i j : ℤ) :
    moment G θ false i j (i+j+2*h)=
      av (spin θ h true i)*av (spin θ h true j)+av (spin θ h false i)*av (spin θ h false j) := by
  rw [moment_angular,angular_product]
  simp only [wt,Bool.false_eq_true,↓reduceIte,one_mul,corr,av_add,av_prod]

theorem positive_product (G : Graph n) (θ : Phase n) (h : ℤ) :
    Positive (fun i j=>moment G θ false i j (i+j+2*h)) := by
  exact pos_congr ((pos_rank (fun i=>av (spin θ h true i))).add
    (pos_rank (fun i=>av (spin θ h false i)))) (moment_product G θ h)

theorem wave_shift (θ : Phase n) (i j f : ℤ) (x y z w : Fin n) :
    wave θ i j (f-2) x y z w+wave θ i j (f+2) x y z w=
      (2*Real.cos (θ x-θ y))*wave θ i j f x y z w := by
  let a := point θ i x y z-point θ j x y w
  let b := half θ x y
  have h1 : a+((f:ℝ)-2)*b=(a+f*b)-(θ x-θ y) := by dsimp [b,half]; ring
  have h2 : a+((f:ℝ)+2)*b=(a+f*b)+(θ x-θ y) := by dsimp [b,half]; ring
  simp only [wave,Int.cast_add,Int.cast_sub,Int.cast_ofNat]
  change Real.cos (a+((f:ℝ)-2)*b)+Real.cos (a+((f:ℝ)+2)*b)=_*Real.cos (a+f*b)
  rw [h1,h2,Real.cos_sub,Real.cos_add (a+f*b) (θ x-θ y)]
  ring

theorem angular_shift (W : Weight n) (θ : Phase n) (i j f : ℤ) :
    angular W θ i j (f-2)+angular W θ i j (f+2)=
    angular (fun x y=>W x y*(2*Real.cos (θ x-θ y))) θ i j f := by
  unfold angular
  rw [int_add]
  simp only [integrate,wave_shift,av_mul,mul_assoc]

end KuramotoCore.Round12.Quartic
end

#print axioms KuramotoCore.Round12.Quartic.positive_product
