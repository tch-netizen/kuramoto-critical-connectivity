import IdealStarSimpleTrial

namespace KuramotoCore.IdealStar

/-- The simple exceptional-row trial tolerates errors in both radial bounds.
Its loss is linear in a nonnegative error, without a nonzero-radius condition. -/
theorem approximate_simple_trial_margin (A B q M r c s e : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hsc : s ≤ c) (hcs : c^2+s^2=1)
    (he : 0 ≤ e) (hA : r*c-e ≤ A) (hM : r*c ≤ M+e) (hq : q ≤ A+B) :
    (q-17*M/6)*s^2-2*e ≤ A*c^2+B*s^2-r := by
  have hm := simple_trial_margin (A+e) B (q+e) (M+e) r c s
    hr hs hsc hcs (by linarith only [hA]) hM (by linarith only [hq])
  have hu := congrArg (fun z : ℝ => e*z) hcs
  dsimp only at hu
  nlinarith only [hm,hu,mul_nonneg he (sq_nonneg c),mul_nonneg he (sq_nonneg s)]

theorem approximate_simple_trial_margin_three_hundredths (A B q M r c s e : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hsc : s ≤ c) (hcs : c^2+s^2=1)
    (he : 0 ≤ e) (hA : r*c-e ≤ A) (hM : r*c ≤ M+e) (hq : q ≤ A+B)
    (hMq : M ≤ 251/1000) (hqq : 748/1000 ≤ q) :
    (3/100 : ℝ)*s^2-2*e ≤ A*c^2+B*s^2-r := by
  have hm := approximate_simple_trial_margin A B q M r c s e hr hs hsc hcs he hA hM hq
  have hk : (3/100 : ℝ) ≤ q-17*M/6 := by linarith only [hMq,hqq]
  have hh := mul_le_mul_of_nonneg_right hk (sq_nonneg s)
  linarith only [hm,hh]

end KuramotoCore.IdealStar

#print axioms KuramotoCore.IdealStar.approximate_simple_trial_margin
#print axioms KuramotoCore.IdealStar.approximate_simple_trial_margin_three_hundredths
