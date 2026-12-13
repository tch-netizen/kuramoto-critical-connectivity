import WeightedOrientationTransportSOS

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.Transport

/-- The symmetric mixed Fourier pair, for arbitrary frequencies. -/
def mix (a b x y : ℝ) : ℝ :=
  (Real.cos (a*x-b*y)+Real.cos (b*x-a*y))/2

theorem mix_half (a b x y : ℝ) :
    mix a b x y =
      Real.cos ((a-b)*(x+y)/2) * Real.cos ((a+b)*(x-y)/2) := by
  unfold mix
  rw [Real.cos_add_cos,
    show (a*x-b*y+(b*x-a*y))/2=(a+b)*(x-y)/2 by ring,
    show (a*x-b*y-(b*x-a*y))/2=(a-b)*(x+y)/2 by ring]
  ring

theorem mix_step (a b x y : ℝ) :
    mix (a+1) (b+1) x y + mix (a-1) (b-1) x y =
      2*Real.cos (x-y)*mix a b x y := by
  rw [mix_half,mix_half,mix_half,
    show a+1-(b+1)=a-b by ring, show a-1-(b-1)=a-b by ring,
    show (a+1+(b+1))*(x-y)/2=(a+b)*(x-y)/2+(x-y) by ring,
    show (a-1+(b-1))*(x-y)/2=(a+b)*(x-y)/2-(x-y) by ring]
  rw [Real.cos_add,Real.cos_sub ((a+b)*(x-y)/2)]
  ring

theorem mix_diag (a x y : ℝ) : mix a a x y = Real.cos (a*(x-y)) := by
  unfold mix
  rw [mul_sub]
  ring

theorem mix_zero_one (x y : ℝ) : mix 0 1 x y = meanCos x y := by
  simp only [mix,zero_mul,one_mul,zero_sub,sub_zero,Real.cos_neg,meanCos]
  ring

theorem mix_one_two (x y : ℝ) :
    mix 1 2 x y = meanCos x y*(2*Real.cos (x-y)-1) := by
  have ht := mix_step 0 1 x y
  have h : mix (-1) 0 x y = meanCos x y := by
    simp only [mix,neg_one_mul,zero_mul,zero_sub,sub_zero,neg_neg,Real.cos_neg,meanCos]
  norm_num only [zero_add,zero_sub,sub_self,show (1:ℝ)+1=2 by norm_num,mix_zero_one,h] at ht
  linarith only [ht]

theorem mix_two_three (x y : ℝ) :
    mix 2 3 x y = meanCos x y*(4*Real.cos (x-y)^2-2*Real.cos (x-y)-1) := by
  have ht := mix_step 1 2 x y
  rw [show (1:ℝ)+1=2 by norm_num, show (2:ℝ)+1=3 by norm_num,
    sub_self, show (2:ℝ)-1=1 by norm_num,mix_zero_one,mix_one_two] at ht
  linarith only [ht]

theorem cross_chord (a b x y : ℝ) :
    (Real.cos (a*x)-Real.cos (a*y))*(Real.cos (b*x)-Real.cos (b*y)) +
    (Real.sin (a*x)-Real.sin (a*y))*(Real.sin (b*x)-Real.sin (b*y)) =
      Real.cos ((a-b)*x)+Real.cos ((a-b)*y)-2*mix a b x y := by
  simp only [mix,sub_mul,Real.cos_sub]
  ring

theorem torque_mix (k x y : ℝ) :
    (Real.sin (k*x)-Real.sin (k*y))*Real.sin (x-y) =
      mix (k-1) (-1) x y - mix (k+1) 1 x y := by
  unfold mix
  rw [show (k-1)*x- -1*y=k*x-(x-y) by ring,
    show -1*x-(k-1)*y= -(k*y+(x-y)) by ring,
    show (k+1)*x-1*y=k*x+(x-y) by ring,
    show 1*x-(k+1)*y= -(k*y-(x-y)) by ring,
    Real.cos_neg,Real.cos_neg,Real.cos_sub (k*x),Real.cos_sub (k*y),
    Real.cos_add (k*x),Real.cos_add (k*y)]
  ring

def C {n : ℕ} (θ : Phase n) (a : ℝ) := cosOrder (fun i => a*θ i)
def S {n : ℕ} (θ : Phase n) (a : ℝ) := sinOrder (fun i => a*θ i)
def moment {n : ℕ} (θ : Phase n) (a b : ℝ) :=
  C θ a*C θ b + S θ a*S θ b

/-- Averaging keeps the actual common phase law, including mixed moments. -/
theorem sum_mix {n : ℕ} (θ : Phase n) (a b : ℝ) :
    (∑ i,∑ j,mix a b (θ i) (θ j)) = moment θ a b := by
  unfold mix moment C S cosOrder sinOrder
  simp only [Real.cos_sub,← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul]
  ring

theorem sum_meanCos {n : ℕ} (θ : Phase n) :
    (∑ i,∑ j,meanCos (θ i) (θ j)) = (n:ℝ)*cosOrder θ := by
  simp only [meanCos,← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,cosOrder]
  ring

end KuramotoCore.Round12.Transport

end

#print axioms KuramotoCore.Round12.Transport.mix_step
#print axioms KuramotoCore.Round12.Transport.cross_chord
#print axioms KuramotoCore.Round12.Transport.torque_mix
#print axioms KuramotoCore.Round12.Transport.sum_mix
