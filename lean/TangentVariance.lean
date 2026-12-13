import TangentCenterPoint
import TangentFaceBound

open scoped BigOperators
noncomputable section
namespace KuramotoCore.QuarterKernel.WeakTangent
open Round12.TinyTrial Round12.Projective

variable {n : ℕ}

theorem center_second_bound {M : ℝ} (hM : 0<M) (G : Graph n) (B : Finset (Fin n))
    (j : Fin n→Fin 4) (t : Phase n) (hn : (B.card:ℝ)=(3+d)*M)
    (hdeg : ∀i,1+2*d-externalMass M B ≤ av M B (fun v=>closedEdge G i v))
    (hs : shift (masses M B j)≤1/10^30) :
    c/2*mom M B j t 2 0 ≤
      slackTerm M G B j t+2*(∑p,debtPair M G B j t p)+
      12*(mom M B j t 2 1+mom M B j t 2 3) := by
  have he :
      av M B (fun i=>c/2*squareAt 0 (j i) (t i)) ≤
      av M B (fun i=>missRow M G B j i*squareAt 0 (j i) (t i)+rowSlack M G B j i*(t i)^2) := by
    apply av_mono hM
    intro i _
    have hn0 := rowSlack_nonneg hM G B j hn hdeg i
    unfold squareAt
    split
    · rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (missRow_slack_lower hM G B j hs i) (sq_nonneg _)
    · rw [mul_zero,mul_zero,zero_add]
      exact mul_nonneg hn0 (sq_nonneg _)
  rw [mul_av,squareAt_mean,av_add] at he
  unfold slackTerm
  linarith only [he,center_miss_bound hM G B j t hs]

theorem loss_components {M : ℝ} (hM : 0<M) (G : Graph n) (B : Finset (Fin n))
    (j : Fin n→Fin 4) (t : Phase n) (hn : (B.card:ℝ)=(3+d)*M)
    (hdeg : ∀i,1+2*d-externalMass M B ≤ av M B (fun v=>closedEdge G i v)) :
    let L := loss M G B j t
    oppMass M G B j≤L ∧ (∑i,(mom M B j t 1 i)^2)≤L ∧ mom M B j t 2 2≤L ∧
      slackTerm M G B j t+2*(∑p,debtPair M G B j t p)≤2*L := by
  have h1 := oppMass_nonneg hM G B j
  have h2 : 0≤∑i,(mom M B j t 1 i)^2 := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have h3 := square_mom_nonneg hM B j t 2
  have h4 := slackTerm_nonneg hM G B j t hn hdeg
  have h5 := Finset.sum_nonneg (s:=Finset.univ) (fun p _=>debtPair_nonneg hM G B j t p)
  dsimp only [loss]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem tangent_variance_bound (M : ℝ) (hM : 0<M) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (B : Finset (Fin n)) (α : ℝ) (j : Fin n→Fin 4)
    (m : Fin n→ℤ) (t : Phase n)
    (hθ : ∀i,θ i=α+QuarterSupport.angle (j i)+t i+(2*Real.pi)*(m i : ℝ))
    (hn : (B.card:ℝ)=(3+d)*M)
    (hdeg : ∀i,1+2*d-externalMass M B ≤ av M B (fun v=>closedEdge G i v))
    (hs : shift (masses M B j)≤1/10^30) (b : ℝ) (hb : 0≤b) (hb1 : b≤1/10^30)
    (ht : ∀i∈B, |t i|≤b) :
    total M B t 2≤20000*(loss M G B j t+b*shift (masses M B j)+b*externalMass M B) := by
  have hf := tangent_face_bound M hM G h B α j m t hθ hdeg (hs.trans (by norm_num)) b hb ht
  have hc := center_second_bound hM G B j t hn hdeg hs
  obtain ⟨ho,hS,h2,hL⟩ := loss_components hM G B j t hn hdeg
  have hV := square_total_nonneg hM B t
  have hO := oppMass_nonneg hM G B j
  have h0 := mul_le_mul_of_nonneg_right
    (show 17/200≤c/2 by linarith only [c_box.1]) (square_mom_nonneg hM B j t 0)
  have hsum : mom M B j t 2 0+mom M B j t 2 1+mom M B j t 2 2+mom M B j t 2 3=
      total M B t 2 := (sum_fin_four_shift (mom M B j t 2) 0).symm.trans (mom_sum M B j t 2)
  have ha : 17/200*total M B t 2≤3*loss M G B j t+
      13*(mom M B j t 2 1+mom M B j t 2 3) := by
    linarith only [hc,h0,h2,hL,hsum,ho,hO,square_mom_nonneg hM B j t 1,
      square_mom_nonneg hM B j t 3]
  have hsmall : b≤1/1000000 := hb1.trans (by norm_num)
  linarith only [ha,hf,hS,ho,hO,hV,mul_le_mul_of_nonneg_right hsmall hV,
    mul_le_mul_of_nonneg_right hsmall hO,mul_nonneg hb (shift_nonneg (masses M B j)),
    mul_nonneg hb (external_nonneg hM B)]

end KuramotoCore.QuarterKernel.WeakTangent
end

#print axioms KuramotoCore.QuarterKernel.WeakTangent.tangent_variance_bound
