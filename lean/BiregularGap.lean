import BiregularFiber

open scoped BigOperators

namespace KuramotoCore.Biregular

variable {I : Type*} [Fintype I] {F : I → Type*} [∀ i, Fintype (F i)]

theorem grounded_norm_bound (hm : ∀ i, 0<Fintype.card (F i)) (u : ∀ i, F i → ℝ)
    (i0 : I) (b0 : F i0) (hanchor : u i0 b0=0) :
    (∑ i, ∑ a, (u i a)^2) ≤
      2*(∑ i, (Fintype.card (F i):ℝ)*(mean (u i)-mean (u i0))^2)+
      (2*(∑ i, (Fintype.card (F i):ℝ))+1)*(∑ i, variance (u i)) := by
  have hx0 : mean (u i0) = -deviation (u i0) b0 := by
    have h := restore (u i0) b0
    rw [hanchor] at h
    linarith
  have h0 : (mean (u i0))^2 ≤ ∑ i, variance (u i) := by
    rw [hx0,neg_sq]
    have h1 : (deviation (u i0) b0)^2 ≤ variance (u i0) :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ b0)
    have h2 : variance (u i0) ≤ ∑ i, variance (u i) :=
      Finset.single_le_sum (fun i _ => variance_nonneg (u i)) (Finset.mem_univ i0)
    exact h1.trans h2
  have hi (i : I) : (∑ a, (u i a)^2) ≤
      2*((Fintype.card (F i):ℝ)*(mean (u i)-mean (u i0))^2)+
      2*(Fintype.card (F i):ℝ)*(∑ j, variance (u j))+variance (u i) := by
    rw [variance_identity (hm i)]
    have hs : (mean (u i))^2 ≤ 2*(mean (u i)-mean (u i0))^2+2*(mean (u i0))^2 := by
      nlinarith [sq_nonneg (mean (u i)-2*mean (u i0))]
    have h1 := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (Fintype.card (F i)) : (0:ℝ)≤_)
    have h2 := mul_le_mul_of_nonneg_left h0 (show (0:ℝ)≤2*Fintype.card (F i) by positivity)
    nlinarith only [h1,h2]
  have hs := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => hi i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at hs
  nlinarith only [hs]

theorem quotient_sub_const (c ρ : I → I → ℝ) (x : I → ℝ) (a : ℝ) :
    quotientForm (F:=F) c ρ (fun i => x i-a) = quotientForm (F:=F) c ρ x := by
  unfold quotientForm
  congr 1
  apply Finset.sum_congr rfl; intro i hi
  apply Finset.sum_congr rfl; intro j hj
  rw [show (x i-a)-(x j-a)=x i-x j by ring]

noncomputable def fiberGap (N κ ℓ : ℝ) : ℝ := min (κ/2) (ℓ/(2*N+1))

theorem fiberGap_pos {N κ ℓ : ℝ} (hN : 0≤N) (hκ : 0<κ) (hℓ : 0<ℓ) :
    0<fiberGap N κ ℓ := by
  unfold fiberGap
  apply lt_min <;> positivity

theorem fiber_grounded_gap (hm : ∀ i, 0<Fintype.card (F i))
    (w : ∀ i j, F i → F j → ℝ) (c ρ : I → I → ℝ)
    (hw : ∀ i j a b, 0≤w i j a b) (hc : ∀ i j, c i j=c j i)
    (hρ : ∀ i j, ρ i j=ρ j i)
    (hrow : ∀ i j a, ∑ b, w i j a b=ρ i j*(Fintype.card (F j):ℝ))
    (hcol : ∀ i j b, ∑ a, w i j a b=ρ i j*(Fintype.card (F i):ℝ))
    (κ ℓ : ℝ) (hκ : 0<κ) (hℓ : 0<ℓ)
    (hcoef : ∀ i, ℓ≤coefficient (F:=F) c ρ i) (i0 : I)
    (hgap : ∀ x : I → ℝ, x i0=0 →
      κ*(∑ i, (Fintype.card (F i):ℝ)*(x i)^2) ≤ quotientForm (F:=F) c ρ x)
    (u : ∀ i, F i → ℝ) (b0 : F i0) (hanchor : u i0 b0=0) :
    fiberGap (∑ i, (Fintype.card (F i):ℝ)) κ ℓ*(∑ i, ∑ a, (u i a)^2) ≤ fiberForm w c u := by
  let N := ∑ i, (Fintype.card (F i):ℝ)
  let η := fiberGap N κ ℓ
  have hN : 0≤N := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hη : 0<η := fiberGap_pos hN hκ hℓ
  have hD : 0≤∑ i, (Fintype.card (F i):ℝ)*(mean (u i)-mean (u i0))^2 :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have hV : 0≤∑ i, variance (u i) := Finset.sum_nonneg (fun _ _ => variance_nonneg _)
  have hQ := hgap (fun i => mean (u i)-mean (u i0)) (by simp)
  rw [quotient_sub_const] at hQ
  have hvar : ℓ*(∑ i, variance (u i)) ≤ ∑ i, coefficient (F:=F) c ρ i*variance (u i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hcoef i) (variance_nonneg (u i)))
  have hform := fiberForm_lower hm w c ρ hw hc hρ hrow hcol u
  have hnorm := mul_le_mul_of_nonneg_left (grounded_norm_bound hm u i0 b0 hanchor) hη.le
  have hηκ : 2*η≤κ := by
    have h := min_le_left (κ/2) (ℓ/(2*N+1))
    change η≤κ/2 at h
    linarith only [h]
  have hηℓ : η*(2*N+1)≤ℓ := by
    apply (le_div_iff₀ (show 0<2*N+1 by positivity)).mp
    exact min_le_right _ _
  have hmeanScaled := mul_le_mul_of_nonneg_right hηκ hD
  have hvarScaled := mul_le_mul_of_nonneg_right hηℓ hV
  dsimp [N] at *
  change η*(∑ i, ∑ a, (u i a)^2)≤fiberForm w c u
  nlinarith only [hQ,hvar,hform,hnorm,hmeanScaled,hvarScaled]

end KuramotoCore.Biregular

#print axioms KuramotoCore.Biregular.fiber_grounded_gap
