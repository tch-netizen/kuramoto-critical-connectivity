import TangentPairBounds
import TangentPriceSum
import TangentCapacity

open scoped BigOperators
noncomputable section
namespace KuramotoCore.QuarterKernel.WeakTangent
open Round12.TinyTrial Round12.Projective

variable {n : ℕ}

theorem fourth_mom_nonneg {M : ℝ} (hM : 0<M) (B : Finset (Fin n)) (j : Fin n→Fin 4)
    (t : Phase n) (p : Fin 4) : 0≤mom M B j t 4 p :=
  av_nonneg hM (fun i _=>by positivity)

theorem tangent_internal (M : ℝ) (hM : 0<M) (G : Graph n) (θ : Phase n) (B : Finset (Fin n)) (α : ℝ)
    (j : Fin n→Fin 4) (m : Fin n→ℤ) (t : Phase n)
    (hθ : ∀i,θ i=α+QuarterSupport.angle (j i)+t i+(2*Real.pi)*(m i : ℝ))
    (hs : shift (masses M B j)≤1/10^30) (b : ℝ) (hb : 0≤b) (hb1 : b≤1/10^30)
    (ht : ∀i∈B,|t i|≤b) (p : Fin 4) :
    let X := masses M B j
    let V := mom M B j t 2
    pairAv M B j p p (pairValue G θ X j t)/2≤
      a p*(X p*V p-(mom M B j t 1 p)^2)+1440*shift X*b*V p+1200*mom M B j t 4 p := by
  let X := masses M B j
  have hrow : pairAv M B j p p (pairValue G θ X j t)≤
      pairAv M B j p p (fun i v=>(a p+720*shift X*b)*(t i-t v)^2+600*((t i)^4+(t v)^4)) := by
    apply pair_mono hM
    intro i hi v hv
    obtain ⟨hi,hj⟩ := Finset.mem_filter.mp hi
    obtain ⟨hv,hk⟩ := Finset.mem_filter.mp hv
    exact pairValue_internal G θ α j m t hθ X hs b hb hb1 p i v hj hk (ht i hi) (ht v hv)
  rw [pair_add,pair_scale,pair_scale,pair_square,pair_power] at hrow
  have hx := (mass_range hs p).2
  have hp := mul_nonneg (shift_nonneg X) hb
  have h1 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hx (square_mom_nonneg hM B j t p)) hp
  have h2 := mul_nonneg hp (sq_nonneg (mom M B j t 1 p))
  have h3 := mul_le_mul_of_nonneg_right hx (fourth_mom_nonneg hM B j t p)
  dsimp only [X] at hrow h1 h2 ⊢
  linarith only [hrow,h1,h2,h3]

theorem tangent_opposite (M : ℝ) (hM : 0<M) (G : Graph n) (θ : Phase n) (B : Finset (Fin n)) (α : ℝ)
    (j : Fin n→Fin 4) (m : Fin n→ℤ) (t : Phase n)
    (hθ : ∀i,θ i=α+QuarterSupport.angle (j i)+t i+(2*Real.pi)*(m i : ℝ))
    (hs : shift (masses M B j)≤1/10^30) (b : ℝ) (hb : 0≤b) (hb1 : b≤1/10^30)
    (ht : ∀i∈B,|t i|≤b) (p : Fin 4) :
    pairAv M B j p (p+2) (pairValue G θ (masses M B j) j t)/2≤
      -av M (group B j p) (oppRow M G B j) := by
  have hrow : pairAv M B j p (p+2) (pairValue G θ (masses M B j) j t)≤
      pairAv M B j p (p+2) (fun i v=> -2*closedEdge G i v) := by
    apply pair_mono hM
    intro i hi v hv
    obtain ⟨hi,hj⟩ := Finset.mem_filter.mp hi
    obtain ⟨hv,hk⟩ := Finset.mem_filter.mp hv
    exact pairValue_opposite G θ α j m t hθ _ hs b hb hb1 p i v hj hk (ht i hi) (ht v hv)
  have he : pairAv M B j p (p+2) (fun i v=>closedEdge G i v)=
      av M (group B j p) (oppRow M G B j) := by
    apply av_congr
    intro i hi
    rw [oppRow,(Finset.mem_filter.mp hi).2]
    rfl
  rw [pair_scale,he] at hrow
  linarith only [hrow]

theorem tangent_next (M : ℝ) (hM : 0<M) (G : Graph n) (θ : Phase n) (B : Finset (Fin n)) (α : ℝ)
    (j : Fin n→Fin 4) (m : Fin n→ℤ) (t : Phase n)
    (hθ : ∀i,θ i=α+QuarterSupport.angle (j i)+t i+(2*Real.pi)*(m i : ℝ))
    (hs : shift (masses M B j)≤1/10^30) (b : ℝ) (hb : 0≤b) (hb1 : b≤1/10^30)
    (ht : ∀i∈B,|t i|≤b) (p : Fin 4) :
    let X := masses M B j
    let S := mom M B j t 1
    let V := mom M B j t 2
    let U := mom M B j t 3
    let W := mom M B j t 4
    pairAv M B j p (p+1) (pairValue G θ X j t)≤
      edgeFull X S V U p+incidencePrice M G B j t p-1/10*debtPair M G B j t p+
      260000*(shift X)^2*(V p+V (p+1))+322000*(W p+W (p+1)) := by
  let X := masses M B j
  have hrow : pairAv M B j p (p+1) (pairValue G θ X j t)≤
      pairAv M B j p (p+1) (fun i v=>edgePoly X p (t i) (t v)+
        (1-closedEdge G i v)*(price X p*(t i)^2+price X (p+1)*(t v)^2)-
        1/10*((1-closedEdge G i v)*missingDebt p (t i) (t v))+
        130000*(shift X)^2*((t i)^2+(t v)^2)+161000*((t i)^4+(t v)^4)) := by
    apply pair_mono hM
    intro i hi v hv
    obtain ⟨hi,hj⟩ := Finset.mem_filter.mp hi
    obtain ⟨hv,hk⟩ := Finset.mem_filter.mp hv
    exact pairValue_next G θ α j m t hθ X hs b hb hb1 p i v hj hk (ht i hi) (ht v hv)
  rw [pair_add,pair_add,pair_sub,pair_add,pair_edgeFull] at hrow
  simp only [pair_scale,pair_power] at hrow
  have he (k : ℕ) (hk : ∀ i,0≤mom M B j t k i) :
      X (p+1)*mom M B j t k p+X p*mom M B j t k (p+1)≤
        2*(mom M B j t k p+mom M B j t k (p+1)) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (mass_range hs (p+1)).2 (hk p))
      (mul_le_mul_of_nonneg_right (mass_range hs p).2 (hk (p+1)))
  have h1 := mul_le_mul_of_nonneg_left (he 2 (square_mom_nonneg hM B j t)) (sq_nonneg (shift X))
  have h2 := he 4 (fourth_mom_nonneg hM B j t)
  dsimp only
  refine hrow.trans ?_
  exact add_le_add (add_le_add le_rfl (by dsimp only [X] at h1 ⊢; linarith only [h1]))
    (by dsimp only [X] at h2; linarith only [h2])

end KuramotoCore.QuarterKernel.WeakTangent
end

#print axioms KuramotoCore.QuarterKernel.WeakTangent.tangent_next
