import TangentFourthPoint
import TangentDebtSum

open scoped BigOperators
noncomputable section

namespace KuramotoCore.QuarterKernel.WeakTangent
open Round12.TinyTrial Round12.Projective

variable {n : ℕ}

theorem tangent_fourth_pair (M : ℝ) (hM : 0<M) (G : Graph n)
    (B : Finset (Fin n)) (j : Fin n→Fin 4) (t : Phase n)
    (b : ℝ) (ht : ∀i∈B, |t i|≤b) (p : Fin 4) :
    av M (group B j p) (fun i=> av M (group B j (p+1))
      (fun v=>(1-closedEdge G i v)*((t i)^4+(t v)^4))) ≤
    4*b^2*debtPair M G B j t p + 6*mom M B j t 2 p*mom M B j t 2 (p+1) := by
  calc
    _ ≤ av M (group B j p) (fun i=> av M (group B j (p+1))
      (fun v=>4*b^2*((1-closedEdge G i v)*missingDebt p (t i) (t v))+
        6*(t i)^2*(t v)^2)) := by
      apply av_mono hM
      intro i hi
      apply av_mono hM
      intro v hv
      exact weighted_fourth_missing p _ _ _ _ (ht i (Finset.mem_filter.mp hi).1)
        (ht v (Finset.mem_filter.mp hv).1) (sub_nonneg.mpr (closedEdge_le_one G i v))
        (sub_le_self 1 (closedEdge_nonneg G i v))
    _ = _ := by
      simp only [av_add,mul_av,av_mul]
      rfl

theorem tangent_mom_product (M : ℝ) (B : Finset (Fin n)) (j : Fin n→Fin 4)
    (t : Phase n) :
    (∑p,mom M B j t 2 p*mom M B j t 2 (p+1)) ≤ (total M B t 2)^2/4 := by
  rw [← mom_sum M B j t 2,Fin.sum_univ_four,Fin.sum_univ_four]
  rw [show (0:Fin 4)+1=1 by decide,show (1:Fin 4)+1=2 by decide,
    show (2:Fin 4)+1=3 by decide,show (3:Fin 4)+1=0 by decide]
  nlinarith only [sq_nonneg (mom M B j t 2 0-mom M B j t 2 1+
    mom M B j t 2 2-mom M B j t 2 3)]

theorem tangent_fourth_miss (M : ℝ) (hM : 0<M) (G : Graph n)
    (B : Finset (Fin n)) (j : Fin n→Fin 4) (t : Phase n)
    (b : ℝ) (ht : ∀i∈B, |t i|≤b) :
    av M B (fun i=>missRow M G B j i*(t i)^4) ≤
    4*b^2*(∑p,debtPair M G B j t p) + 3/2*(total M B t 2)^2 := by
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun p _=> tangent_fourth_pair M hM G B j t b ht p)
  rw [missRow_weighted M G B j (fun i => (t i)^4),Finset.sum_add_distrib,
    ← Finset.mul_sum] at he
  have hm : (∑p,6*mom M B j t 2 p*mom M B j t 2 (p+1)) ≤
      3/2*(total M B t 2)^2 := by
    simp_rw [mul_assoc,← Finset.mul_sum]
    linarith only [tangent_mom_product M B j t]
  exact he.trans (add_le_add le_rfl hm)

theorem tangent_fourth_slack (M : ℝ) (hM : 0<M) (G : Graph n)
    (B : Finset (Fin n)) (j : Fin n→Fin 4) (t : Phase n)
    (hn : (B.card:ℝ)=(3+d)*M)
    (hdeg : ∀i,1+2*d-externalMass M B ≤ av M B (fun v=>closedEdge G i v))
    (b : ℝ) (ht : ∀i∈B, |t i|≤b) :
    av M B (fun i=>rowSlack M G B j i*(t i)^4) ≤ b^2*slackTerm M G B j t := by
  rw [slackTerm,← mul_av]
  apply av_mono hM
  intro i hi
  have hs : (t i)^2≤b^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ht i hi) 2
  nlinarith only [mul_le_mul_of_nonneg_right hs
    (mul_nonneg (rowSlack_nonneg hM G B j hn hdeg i) (sq_nonneg (t i)))]

end KuramotoCore.QuarterKernel.WeakTangent
end

#print axioms KuramotoCore.QuarterKernel.WeakTangent.tangent_fourth_miss
#print axioms KuramotoCore.QuarterKernel.WeakTangent.tangent_fourth_slack
