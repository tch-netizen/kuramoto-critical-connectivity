import BiregularPair

open scoped BigOperators

namespace KuramotoCore.Biregular

variable {I : Type*} [Fintype I] {F : I → Type*} [∀ i, Fintype (F i)]

noncomputable def fiberForm (w : ∀ i j, F i → F j → ℝ) (c : I → I → ℝ)
    (u : ∀ i, F i → ℝ) : ℝ :=
  (1/2:ℝ)*(∑ i, pair (fun _ _ => 1) (u i) (u i))+
    (1/2:ℝ)*∑ i, ∑ j, c i j*pair (w i j) (u i) (u j)

noncomputable def quotientForm (c ρ : I → I → ℝ) (x : I → ℝ) : ℝ :=
  (1/2:ℝ)*∑ i, ∑ j, c i j*ρ i j*(Fintype.card (F i):ℝ)*
    (Fintype.card (F j):ℝ)*(x i-x j)^2

noncomputable def coefficient (c ρ : I → I → ℝ) (i : I) : ℝ :=
  (Fintype.card (F i):ℝ)+2*∑ j, min (c i j) 0*ρ i j*(Fintype.card (F j):ℝ)

theorem symmetric_variance_sum (b : I → I → ℝ) (m V : I → ℝ)
    (hb : ∀ i j, b i j=b j i) :
    (∑ i, ∑ j, b i j*(m j*V i+m i*V j)) =
      2*∑ i, (∑ j, b i j*m j)*V i := by
  simp_rw [mul_add,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j => b i j*(m i*V j))]
  have he : (∑ j, ∑ i, b i j*(m i*V j)) = ∑ i, ∑ j, b i j*(m j*V i) := by
    apply Finset.sum_congr rfl; intro i hi
    apply Finset.sum_congr rfl; intro j hj
    rw [hb j i]
  rw [he]
  simp only [← mul_assoc,Finset.sum_mul]
  ring

theorem fiberForm_decomposition (hm : ∀ i, 0<Fintype.card (F i))
    (w : ∀ i j, F i → F j → ℝ) (c ρ : I → I → ℝ)
    (hrow : ∀ i j a, ∑ b, w i j a b=ρ i j*(Fintype.card (F j):ℝ))
    (hcol : ∀ i j b, ∑ a, w i j a b=ρ i j*(Fintype.card (F i):ℝ))
    (u : ∀ i, F i → ℝ) :
    fiberForm w c u = quotientForm (F:=F) c ρ (fun i => mean (u i))+
      (∑ i, (Fintype.card (F i):ℝ)*variance (u i))+
      (1/2:ℝ)*∑ i, ∑ j, c i j*pair (w i j) (deviation (u i)) (deviation (u j)) := by
  have hdiag (i : I) : pair (fun _ _ => 1) (u i) (u i) =
      2*(Fintype.card (F i):ℝ)*variance (u i) := by
    rw [full_pair (hm i) (hm i)]
    ring
  have hcross (i j : I) : c i j*pair (w i j) (u i) (u j) =
      c i j*ρ i j*(Fintype.card (F i):ℝ)*(Fintype.card (F j):ℝ)*(mean (u i)-mean (u j))^2+
      c i j*pair (w i j) (deviation (u i)) (deviation (u j)) := by
    rw [pair_decomposition (hm i) (hm j) (w i j) (ρ i j) (hrow i j) (hcol i j)]
    ring
  unfold fiberForm quotientForm
  simp_rw [hdiag,hcross]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum, mul_assoc]
  ring

theorem fiberForm_lower (hm : ∀ i, 0<Fintype.card (F i))
    (w : ∀ i j, F i → F j → ℝ) (c ρ : I → I → ℝ)
    (hw : ∀ i j a b, 0≤w i j a b)
    (hc : ∀ i j, c i j=c j i) (hρ : ∀ i j, ρ i j=ρ j i)
    (hrow : ∀ i j a, ∑ b, w i j a b=ρ i j*(Fintype.card (F j):ℝ))
    (hcol : ∀ i j b, ∑ a, w i j a b=ρ i j*(Fintype.card (F i):ℝ))
    (u : ∀ i, F i → ℝ) :
    quotientForm (F:=F) c ρ (fun i => mean (u i))+
      (∑ i, coefficient (F:=F) c ρ i*variance (u i)) ≤ fiberForm w c u := by
  have hp (i j : I) :
      2*(min (c i j) 0*ρ i j)*((Fintype.card (F j):ℝ)*variance (u i)+
        (Fintype.card (F i):ℝ)*variance (u j)) ≤
      c i j*pair (w i j) (deviation (u i)) (deviation (u j)) := by
    by_cases h : 0≤c i j
    · rw [min_eq_right h]
      have hz := mul_nonneg h (pair_nonneg (w i j) (hw i j) (deviation (u i)) (deviation (u j)))
      simpa only [zero_mul,mul_zero] using hz
    · rw [min_eq_left (le_of_not_ge h)]
      have hz := mul_le_mul_of_nonpos_left
        (deviation_pair_le (w i j) (ρ i j) (hw i j) (hrow i j) (hcol i j) (u i) (u j))
        (le_of_not_ge h)
      nlinarith only [hz]
  have hsum := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => hp i j))
  have hb (i j : I) : min (c i j) 0*ρ i j=min (c j i) 0*ρ j i := by rw [hc i j,hρ i j]
  have he := symmetric_variance_sum (fun i j => min (c i j) 0*ρ i j)
    (fun i => (Fintype.card (F i):ℝ)) (fun i => variance (u i)) hb
  have hlhs : (∑ i, ∑ j, 2*(min (c i j) 0*ρ i j)*
      ((Fintype.card (F j):ℝ)*variance (u i)+(Fintype.card (F i):ℝ)*variance (u j))) =
      4*∑ i, (∑ j, min (c i j) 0*ρ i j*(Fintype.card (F j):ℝ))*variance (u i) := by
    simp only [mul_assoc,← Finset.mul_sum]
    have hh := congrArg (fun z : ℝ => 2*z) he
    simp only [mul_assoc] at hh
    linarith only [hh]
  rw [hlhs] at hsum
  have hcoef : (∑ i, coefficient (F:=F) c ρ i*variance (u i)) =
      (∑ i, (Fintype.card (F i):ℝ)*variance (u i))+
      2*∑ i, (∑ j, min (c i j) 0*ρ i j*(Fintype.card (F j):ℝ))*variance (u i) := by
    unfold coefficient
    simp only [add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  rw [hcoef,fiberForm_decomposition hm w c ρ hrow hcol u]
  linarith only [hsum]

end KuramotoCore.Biregular

#print axioms KuramotoCore.Biregular.fiberForm_lower
