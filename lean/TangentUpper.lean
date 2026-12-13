import TangentAssembly
import TangentTotalCost
import TangentLower
import TangentVariance
import TangentFourth
import WeakTangentAbsorption

open scoped BigOperators
noncomputable section
namespace KuramotoCore.QuarterKernel.WeakTangent
open Round12.TinyTrial Round12.Projective
open Round12.WeakStray

variable {n : ℕ}

theorem fourth_total_nonneg {M : ℝ} (hM : 0<M) (B : Finset (Fin n)) (t : Phase n) :
    0≤total M B t 4 := av_nonneg hM (fun _ _=>by positivity)

theorem tangent_upper (M : ℝ) (hM : 0<M) (G : Graph n) (θ : Phase n) (B : Finset (Fin n)) (α : ℝ)
    (j : Fin n→Fin 4) (m : Fin n→ℤ) (t : Phase n)
    (hθ : ∀i,θ i=α+QuarterSupport.angle (j i)+t i+(2*Real.pi)*(m i : ℝ))
    (hs : shift (masses M B j)≤1/10^30) (b : ℝ) (hb : 0≤b) (hb1 : b≤1/10^30)
    (ht : ∀i∈B,|t i|≤b)
    (h : IsLocalMinimum G θ) (hn : (B.card:ℝ)=(3+d)*M)
    (hdeg : ∀i,1+2*d-externalMass M B≤av M B (fun v=>closedEdge G i v))
    (hz : (∑i∈B,t i)=0) :
    let X := masses M B j
    let V := total M B t 2
    let O := oppMass M G B j
    tangentValue M G θ B j t≤
      -5/1000*shift X*V-5/100*loss M G B j t+
      10^7*((shift X*b+(shift X)^2)*V+V^2+total M B t 4+externalMass M B*V+O*V+b^2*O) := by
  have hQ := tangent_assembly M hM G θ B α j m t hθ hs b hb hb1 ht
  have hR := tangent_price_sum M hM G B j t hn hdeg hs b ht
  have hH := complete_sum_bound M hM G h B α j m t hθ hn hdeg hs b hb ht hz
  have hZ := Finset.sum_nonneg (s:=Finset.univ) (fun p _=>debtPair_nonneg hM G B j t p)
  have hS : 0≤∑i,(mom M B j t 1 i)^2 := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  exact tangent_upper_scalar _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hb (shift_nonneg (masses M B j)) (external_nonneg hM B) (square_total_nonneg hM B t)
    (fourth_total_nonneg hM B t) (oppMass_nonneg hM G B j)
    (slackTerm_nonneg hM G B j t hn hdeg) (square_mom_nonneg hM B j t 2) hS hZ hQ hR hH

theorem variance_controls (hn : 0<n) (B : Finset (Fin n)) (t : Phase n)
    (M : ℝ) (hM : 0<M) (hnB : (B.card:ℝ)=(3+d)*M)
    (b : ℝ) (hb : 0≤b) (ht : ∀i∈B,|t i|≤b)
    (hβ : ((outside B).card:ℝ)≤weakShiftRadius^2*(n:ℝ)/100)
    (htorque : ((∑ i∈B,|t i|)+((outside B).card:ℝ))/(n:ℝ)≤
      (1/800000)*(weakFar weakShiftRadius)^3/10000000) :
    total M B t 2≤4*b^2 ∧
    total M B t 2≤4*b*(1/800000)*(weakFar weakShiftRadius)^3/10^7 := by
  have hNM := tangent_lower_size B M hM hnB hβ
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hi := (div_le_iff₀ hnR).mp htorque
  have hcount : (B.card:ℝ)≤4*M := by
    rw [hnB]
    exact mul_le_mul_of_nonneg_right (by linarith only [d_box.2]) hM.le
  constructor
  · have h1 := av_mono hM (B:=B) (f:=fun i=>(t i)^2) (g:=fun _=>b^2)
      (fun i hi=>by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ht i hi) 2)
    rw [av_const] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ hM).mpr hcount) (sq_nonneg b))
  · have hsmall := weakFar_pos weakShiftRadius_pos
    have h1 : (∑i∈B,(t i)^2)≤b*(∑i∈B,|t i|) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      simpa only [← pow_two,sq_abs] using mul_le_mul_of_nonneg_right (ht i hi) (abs_nonneg (t i))
    have h2 := mul_le_mul_of_nonneg_left hNM
      (by positivity : 0≤(1/800000)*(weakFar weakShiftRadius)^3/10000000)
    have h3 : (∑i∈B,|t i|)≤(1/800000)*(weakFar weakShiftRadius)^3/10000000*(4*M) :=
      le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) (hi.trans h2)
    apply (div_le_iff₀ hM).mpr
    linarith only [h1,mul_le_mul_of_nonneg_left h3 hb]

end KuramotoCore.QuarterKernel.WeakTangent
end

#print axioms KuramotoCore.QuarterKernel.WeakTangent.tangent_upper
