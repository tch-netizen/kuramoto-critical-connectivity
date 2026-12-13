import TangentFourthPair

open scoped BigOperators
noncomputable section

namespace KuramotoCore.QuarterKernel.WeakTangent
open Round12.TinyTrial Round12.Projective

variable {n : ℕ}

/-- The missing-interface and row-slack estimates retain the separate coefficients
of the complete variance square and the width-weighted loss. -/
theorem tangent_fourth_separate (M : ℝ) (hM : 0<M) (G : Graph n)
    (B : Finset (Fin n)) (j : Fin n→Fin 4) (t : Phase n)
    (hn : (B.card:ℝ)=(3+d)*M)
    (hdeg : ∀i,1+2*d-externalMass M B ≤ av M B (fun v=>closedEdge G i v))
    (hshift : shift (masses M B j)≤1/10^30)
    (b : ℝ) (ht : ∀i∈B, |t i|≤b) :
    total M B t 4 ≤ 18*(total M B t 2)^2+48*b^2*loss M G B j t := by
  have hl : 1/12*total M B t 4 ≤ av M B (fun i=>
      missRow M G B j i*(t i)^4+rowSlack M G B j i*(t i)^4) := by
    rw [total,← mul_av]
    apply av_mono hM
    intro i _
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right
      ((by linarith only [c_box.1] : (1:ℝ)/12≤c/2).trans (missRow_slack_lower hM G B j hshift i))
      (by positivity)
  rw [av_add] at hl
  have he := hl.trans (add_le_add (tangent_fourth_miss M hM G B j t b ht)
    (tangent_fourth_slack M hM G B j t hn hdeg b ht))
  have hs : slackTerm M G B j t + ∑p,debtPair M G B j t p ≤ loss M G B j t := by
    have hm : 0≤∑p,(mom M B j t 1 p)^2 := Finset.sum_nonneg fun _ _=>sq_nonneg _
    unfold loss
    linarith only [hm,oppMass_nonneg hM G B j,square_mom_nonneg hM B j t 2]
  nlinarith only [he,mul_le_mul_of_nonneg_left hs (sq_nonneg b),
    mul_nonneg (sq_nonneg b) (slackTerm_nonneg hM G B j t hn hdeg)]

theorem tangent_fourth_bound (M : ℝ) (hM : 0<M) (G : Graph n)
    (B : Finset (Fin n)) (j : Fin n→Fin 4) (t : Phase n)
    (hn : (B.card:ℝ)=(3+d)*M)
    (hdeg : ∀i,1+2*d-externalMass M B ≤ av M B (fun v=>closedEdge G i v))
    (hshift : shift (masses M B j)≤1/10^30)
    (b : ℝ) (ht : ∀i∈B, |t i|≤b) :
    total M B t 4 ≤ 100*((total M B t 2)^2+b^2*loss M G B j t) := by
  nlinarith only [tangent_fourth_separate M hM G B j t hn hdeg hshift b ht,
    sq_nonneg (total M B t 2),mul_nonneg (sq_nonneg b) (loss_nonneg hM G B j t hn hdeg)]

end KuramotoCore.QuarterKernel.WeakTangent
end

#print axioms KuramotoCore.QuarterKernel.WeakTangent.tangent_fourth_separate
#print axioms KuramotoCore.QuarterKernel.WeakTangent.tangent_fourth_bound
