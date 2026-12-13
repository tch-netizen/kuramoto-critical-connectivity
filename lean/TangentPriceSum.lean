import TangentDebtNonneg
import TangentDebtSum
import WeakTangentPrices

open scoped BigOperators
noncomputable section

namespace KuramotoCore.QuarterKernel.WeakTangent
open Round12.TinyTrial Round12.Projective

variable {n : ℕ}

def incidencePrice (M : ℝ) (G : Graph n) (B : Finset (Fin n))
    (j : Fin n→Fin 4) (t : Phase n) (p : Fin 4) : ℝ :=
  av M (group B j p) (fun i=> av M (group B j (p+1))
    (fun v=>(1-closedEdge G i v)*
      (price (masses M B j) p*(t i)^2+price (masses M B j) (p+1)*(t v)^2)))

theorem incidencePrice_sum (M : ℝ) (G : Graph n) (B : Finset (Fin n))
    (j : Fin n→Fin 4) (t : Phase n) :
    (∑p,incidencePrice M G B j t p)=
    av M B (fun i=>missRow M G B j i*(price (masses M B j) (j i)*(t i)^2)) := by
  rw [← missRow_weighted M G B j (fun i=>price (masses M B j) (j i)*(t i)^2)]
  apply Finset.sum_congr rfl
  intro p _
  apply av_congr
  intro i hi
  apply av_congr
  intro v hv
  rw [(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hv).2]

theorem tangent_price_moment (M : ℝ) (B : Finset (Fin n)) (j : Fin n→Fin 4)
    (t : Phase n) :
    av M B (fun i=>price (masses M B j) (j i)*D (masses M B j) (j i)*(t i)^2) =
    ∑p,price (masses M B j) p*D (masses M B j) p*mom M B j t 2 p := by
  rw [← av_groups M B j]
  apply Finset.sum_congr rfl
  intro p _
  rw [mom,← mul_av]
  apply av_congr
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

private theorem scalar_price (P D₀ u o s x b : ℝ) (hp : 4≤P ∧ P≤12)
    (hu : 0≤u) (ho : 0≤o) (hs : 0≤D₀+u+o-s) (hx : |x|≤b) :
    s*(P*x^2) ≤ P*D₀*x^2-4*((D₀+u+o-s)*x^2) + 12*u*x^2+12*b^2*o := by
  have he : x^2≤b^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  nlinarith only [mul_le_mul_of_nonneg_right hp.1 (mul_nonneg hs (sq_nonneg x)),
    mul_le_mul_of_nonneg_right hp.2 (mul_nonneg hu (sq_nonneg x)),
    mul_le_mul_of_nonneg_right hp.2 (mul_nonneg ho (sq_nonneg x)),
    mul_le_mul_of_nonneg_right he ho]

/-- Endpoint prices on missing adjacent pairs pay the degree charge. At least
four units of price are retained on every nonnegative row slack. -/
theorem tangent_price_sum (M : ℝ) (hM : 0<M) (G : Graph n)
    (B : Finset (Fin n)) (j : Fin n→Fin 4) (t : Phase n)
    (hn : (B.card:ℝ)=(3+d)*M)
    (hdeg : ∀i,1+2*d-externalMass M B ≤ av M B (fun v=>closedEdge G i v))
    (hshift : shift (masses M B j)≤1/10^30)
    (b : ℝ) (ht : ∀i∈B, |t i|≤b) :
    (∑p,incidencePrice M G B j t p) ≤
      (∑p,price (masses M B j) p*D (masses M B j) p*mom M B j t 2 p) -
        4*slackTerm M G B j t + 12*externalMass M B*total M B t 2 +
        24*b^2*oppMass M G B j := by
  rw [incidencePrice_sum]
  calc
    _ ≤ av M B (fun i=>
        price (masses M B j) (j i)*D (masses M B j) (j i)*(t i)^2 -
        4*(rowSlack M G B j i*(t i)^2)+12*externalMass M B*(t i)^2+
        12*b^2*oppRow M G B j i) := by
      apply av_mono hM
      intro i hi
      exact scalar_price _ _ _ _ _ _ b (price_bound _ hshift (j i))
        (external_nonneg hM B) (oppRow_nonneg hM G B j i)
        (rowSlack_nonneg hM G B j hn hdeg i) (ht i hi)
    _ = _ := by
      rw [av_add,av_add,av_sub,tangent_price_moment,mul_av,mul_av,mul_av]
      unfold slackTerm total oppMass
      ring

end KuramotoCore.QuarterKernel.WeakTangent
end

#print axioms KuramotoCore.QuarterKernel.WeakTangent.tangent_price_sum
