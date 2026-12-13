import QuadrupoleBalance
import ClosedDegreeSynchronization

noncomputable section

namespace KuramotoCore.Round12.Quadrupole

variable {n : ℕ}

/-- Exact decomposition for the principal second-harmonic direction.
The first term includes both Hessian and padded missing-pair variance. -/
theorem axis_budget (hn : 0<n) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (q φ X : ℝ)
    (hX : (∑i,axis θ φ i^2)=X)
    (hY : weightedOrderNormSq θ (axis θ φ)=X^2) :
    (n:ℝ)*q*(2*hessianForm G θ (axis θ φ)+pairVariance G q (axis θ φ) (axisMean θ φ))+
    (n:ℝ)*(q*torqueCost G q θ-((n:ℝ)-X)*orderNormSq θ)+
    2*q*((n:ℝ)-2*q)*(orderNormSq θ-(∑i,axis θ φ i)^2)+
    ((n:ℝ)-2*q)^2*orderNormSq θ=
    (n:ℝ)*(2*q*X-orderNormSq θ)*(2*q-X) := by
  have hb := localMinimum_axis_centered hn G h q φ
  rw [hX,hY] at hb
  linear_combination q*hb

theorem principal_budget (hn : 0<n) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (q : ℝ) (hq : 0<q) (hq' : 2*q≤(n:ℝ))
    (hmiss : ∀i,missingCount G i≤q) :
    ∃φ : ℝ, (∑i,axis θ φ i^2)=((n:ℝ)+secondNorm θ)/2 ∧
      (n:ℝ)*q*(2*hessianForm G θ (axis θ φ)+pairVariance G q (axis θ φ) (axisMean θ φ))+
      ((n:ℝ)-2*q)^2*orderNormSq θ≤
      (n:ℝ)*(q*((n:ℝ)+secondNorm θ)-orderNormSq θ)*(2*q-((n:ℝ)+secondNorm θ)/2) := by
  obtain ⟨φ,hX,hY⟩ := PrincipalHarmonic.exists_principal_direction θ
  refine ⟨φ,hX,?_⟩
  let X := ((n:ℝ)+secondNorm θ)/2
  have hs := axis_budget hn G h q φ X hX hY
  have ht := (transverse_square_sum_lower θ).trans (padded_torque G q hq hmiss h)
  have hn' : (0:ℝ)≤n := Nat.cast_nonneg _
  have ht' : 0≤(n:ℝ)*(q*torqueCost G q θ-((n:ℝ)-X)*orderNormSq θ) := by
    apply mul_nonneg hn'
    dsimp only [X]
    linarith only [ht]
  have hr := mul_nonneg (mul_nonneg (show 0≤2*q by positivity) (sub_nonneg.mpr hq'))
    (sub_nonneg.mpr (axis_order_le θ φ))
  dsimp only [X] at hs ht'
  linarith only [hs,ht',hr]

theorem moments (hn : 0<n) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (q : ℝ) (hq : 0<q) (hq' : 2*q≤(n:ℝ))
    (hmiss : ∀i,missingCount G i≤q) :
    ((n:ℝ)-2*q)^2*orderNormSq θ≤
      (n:ℝ)*(q*((n:ℝ)+secondNorm θ)-orderNormSq θ)*(2*q-((n:ℝ)+secondNorm θ)/2) := by
  obtain ⟨φ,_,hs⟩ := principal_budget hn G h q hq hq' hmiss
  have hh := localMinimum_hessian_nonneg G h (axis θ φ)
  have hv := pairVariance_nonneg G q hmiss (axis θ φ) (axisMean θ φ)
  exact le_trans (le_add_of_nonneg_left (by positivity)) hs

theorem closed_moments (hn : 0<n) (G : Graph n) {θ : Phase n} (h : IsLocalMinimum G θ)
    (hns : ¬ Synchronous θ) (μ : ℝ) (hμ : 1/2<μ)
    (hdeg : μ*(n:ℝ)≤(minimumDegree G:ℝ)+1) :
    (2*μ-1)^2*(n:ℝ)*orderNormSq θ≤
       ((1-μ)*(n:ℝ)*((n:ℝ)+secondNorm θ)-orderNormSq θ)*
       ((3-4*μ)*(n:ℝ)-secondNorm θ)/2 ∧
    secondNorm θ ≤ (3-4*μ)*(n:ℝ) := by
  classical
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hμ' : μ<3/4 := by
    by_contra! hμ'
    exact hns (localMinimum_synchronous_closed_degree hn G
      ((mul_le_mul_of_nonneg_right hμ' hn'.le).trans hdeg) h)
  let q := (1-μ)*(n:ℝ)
  have hq : 0<q := mul_pos (by linarith only [hμ']) hn'
  have hq' : 2*q≤(n:ℝ) := by
    dsimp only [q]
    nlinarith only [hμ,hn']
  have hmiss (i : Fin n) : missingCount G i≤q := by
    have hm : minimumDegree G ≤ G.degree i := G.minDegree_le_degree i
    have hmR : (minimumDegree G : ℝ) ≤ (G.degree i : ℝ) := by exact_mod_cast hm
    have he := degree_add_missingCount G i
    dsimp only [q]
    linarith only [hmR,he,hdeg]
  have hc := moments hn G h q hq hq' hmiss
  have hm := (localMinimum_closed_degree_order_bounds hn G μ hμ
    (by linarith only [hμ']) hdeg h hns).1
  have ht : 0<q*((n:ℝ)+secondNorm θ)-orderNormSq θ := by
    have hr : orderNormSq θ≤q^2 := by simpa only [q,mul_pow] using hm
    have hp : q<(n:ℝ)+secondNorm θ := by linarith only [hq,hq',secondNorm_nonneg θ]
    linarith only [hr,mul_lt_mul_of_pos_left hp hq]
  have hb : 0≤2*q-((n:ℝ)+secondNorm θ)/2 := by
    apply nonneg_of_mul_nonneg_right _ (mul_pos hn' ht)
    exact le_trans (mul_nonneg (sq_nonneg _) (orderNormSq_nonneg θ)) hc
  dsimp only [q] at hc hb
  constructor
  · apply (mul_le_mul_left hn').mp
    linarith only [hc]
  · linarith only [hb]

/-- Global linear second-harmonic bound, with no angular localization hypothesis. -/
theorem localMinimum_second_cap (hn : 0<n) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (hns : ¬ Synchronous θ) (μ : ℝ) (hμ : 1/2<μ)
    (hdeg : μ*(n:ℝ)≤(minimumDegree G:ℝ)+1) :
    secondNorm θ ≤ (3-4*μ)*(n:ℝ) :=
  (closed_moments hn G h hns μ hμ hdeg).2

end KuramotoCore.Round12.Quadrupole
end

#print axioms KuramotoCore.Round12.Quadrupole.axis_budget
#print axioms KuramotoCore.Round12.Quadrupole.principal_budget
#print axioms KuramotoCore.Round12.Quadrupole.closed_moments
#print axioms KuramotoCore.Round12.Quadrupole.localMinimum_second_cap
