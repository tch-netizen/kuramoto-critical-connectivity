import WeightedOrientationTransportHarmonics

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.Transport

theorem Q_mix (x y : ℝ) :
    Q (Real.cos (x-y)) (meanCos x y) =
      75040/100000 - 91210/100000*meanCos x y + 74742/100000*mix 1 1 x y -
      (14818/100000*mix 1 1 x y + 24990/100000*mix 2 2 x y +
        9949/100000*mix 3 3 x y - 2*(7885/100000)*mix 1 2 x y -
        2*(14382/100000)*mix 2 3 x y) := by
  rw [mix_diag,mix_diag,mix_diag,mix_one_two,mix_two_three,one_mul,
    Real.cos_two_mul (x-y),Real.cos_three_mul (x-y)]
  unfold Q
  ring

theorem scalar_gram (x y z : ℝ) :
    0 ≤ 14818/100000*x^2 + 24990/100000*y^2 + 9949/100000*z^2 -
      2*(7885/100000)*x*y - 2*(14382/100000)*y*z := by
  rw [show 14818/100000*x^2 + 24990/100000*y^2 + 9949/100000*z^2 -
      2*(7885/100000)*x*y - 2*(14382/100000)*y*z =
      7409/50000*(x-7885/14818*y)^2 +
      61625719/296360000*(y-213112476/308128595*z)^2 +
      587761823/30812859500000*z^2 by ring]
  positivity

theorem moment_gram {n : ℕ} (θ : Phase n) :
    0 ≤ 14818/100000*moment θ 1 1 + 24990/100000*moment θ 2 2 +
        9949/100000*moment θ 3 3 - 2*(7885/100000)*moment θ 1 2 -
        2*(14382/100000)*moment θ 2 3 := by
  unfold moment
  linarith only [scalar_gram (C θ 1) (C θ 2) (C θ 3),scalar_gram (S θ 1) (S θ 2) (S θ 3)]

theorem moment_one {n : ℕ} (θ : Phase n) :
    moment θ 1 1 = orderNormSq θ := by
  simp only [moment,C,S,one_mul,orderNormSq,sq]

/-- The pairwise majorant is useful globally because the entire surplus is
a negative semidefinite combination of the first three empirical harmonics. -/
theorem sum_Q_le {n : ℕ} (θ : Phase n) :
    (∑ i,∑ j,Q (Real.cos (θ i-θ j)) (meanCos (θ i) (θ j))) ≤
      75040/100000*(n:ℝ)^2 - 91210/100000*(n:ℝ)*cosOrder θ +
        74742/100000*orderNormSq θ := by
  simp only [Q_mix,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,sum_meanCos,sum_mix]
  rw [← moment_one]
  linarith only [moment_gram θ]

theorem gap (n r : ℝ) (hn : 0 < n) (hlo : 23/200*n ≤ r) (hhi : r ≤ 1/2*n) :
    75040/100000*n^2 - 91210/100000*n*r + 74742/100000*r^2 <
      6929/10000*n*(n-46677/100000*r) := by
  have hp := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
  have hq := mul_nonneg (sub_nonneg.mpr hlo) hn.le
  nlinarith only [hp,hq,sq_pos_of_pos hn]

end KuramotoCore.Round12.Transport

end

#print axioms KuramotoCore.Round12.Transport.sum_Q_le
#print axioms KuramotoCore.Round12.Transport.gap
