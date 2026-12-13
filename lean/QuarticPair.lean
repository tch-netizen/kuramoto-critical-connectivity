import QuarticAngular

open scoped BigOperators
noncomputable section
namespace KuramotoCore.Round12.Quartic
open Projective

variable {n : ℕ}

variable {α : Type}

theorem positive_integral (W : Weight n) (hW : ∀x y,0≤W x y)
    (F : α → Fin n → Fin n → Fin n → ℝ) :
    Positive (fun i j=>integrate W (fun x y z w=>F i x y z*F j x y w)) := by
  simp only [integrate,av_prod]
  refine pos_av (fun x i j=>av (fun y=>W x y*(av (F i x y)*av (F j x y)))) ?_
  intro x
  exact pos_av _ (fun y=>(pos_rank (fun i=>av (F i x y))).mul (hW x y))

def pairKernel (W : Weight n) (θ : Phase n) (s u : Bool) (i j : ℤ × ℤ) : ℝ :=
  angular W θ i.1 j.1 (i.2-j.2) + pol s * angular W θ i.1 (-j.1) (i.2-j.2) +
  pol u * angular W θ i.1 j.1 (i.2+j.2) + pol s * pol u * angular W θ i.1 (-j.1) (i.2+j.2)

def pairFeature (θ : Phase n) (s u : Bool) (i : ℤ × ℤ) (x y z : Fin n) : ℝ :=
  2*osc s (point θ i.1 x y z)*osc u (i.2*half θ x y)

theorem cos_factor (s u : Bool) (a b c d : ℝ) :
    Real.cos (a-b)*Real.cos (c-d)+pol s*(Real.cos (a+b)*Real.cos (c-d))+
      pol u*(Real.cos (a-b)*Real.cos (c+d))+
      pol s*pol u*(Real.cos (a+b)*Real.cos (c+d)) =
    2*osc s a*osc u c*(2*osc s b*osc u d) := by
  linear_combination (Real.cos (c-d)+pol u*Real.cos (c+d))*osc_pair s a b +
    (2*osc s a*osc s b)*osc_pair u c d

theorem pair_positive (W : Weight n) (hs : ∀x y,W x y=W y x) (hW : ∀x y,0≤W x y)
    (θ : Phase n) (s u : Bool) : Positive (pairKernel W θ s u) := by
  apply pos_congr (positive_integral W hW (pairFeature θ s u))
  intro i j
  simp only [pairKernel,angular_cos W hs,int_mul,int_add]
  apply int_congr
  intro x y z w
  have hj : point θ (-j.1) x y w= -point θ j.1 x y w := by
    simp only [point,Int.cast_neg,neg_mul]
  simp only [pairFeature,hj,sub_neg_eq_add,Int.cast_sub,Int.cast_add,sub_mul,add_mul]
  exact cos_factor s u _ _ _ _

end KuramotoCore.Round12.Quartic
end

#print axioms KuramotoCore.Round12.Quartic.pair_positive
