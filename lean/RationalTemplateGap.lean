import FiniteQuadraticGap
import BiregularGap

open scoped BigOperators

namespace KuramotoCore.RationalTemplate

noncomputable def cosine {n : ℕ} (θ : Phase n) (i j : Fin n) : ℝ := Real.cos (θ i-θ j)

noncomputable def quotient {n : ℕ} (x : Phase n) (ρ : Fin n → Fin n → ℝ)
    (θ y : Phase n) : ℝ :=
  (1/2:ℝ)*∑ i, ∑ j, cosine θ i j*ρ i j*x i*x j*(y i-y j)^2

noncomputable def coefficient {n : ℕ} (x : Phase n) (ρ : Fin n → Fin n → ℝ)
    (θ : Phase n) (i : Fin n) : ℝ :=
  x i+2*∑ j, min (cosine θ i j) 0*ρ i j*x j

theorem cosine_symm {n : ℕ} (θ : Phase n) (i j : Fin n) :
    cosine θ i j=cosine θ j i := by
  unfold cosine
  rw [← Real.cos_neg (θ i-θ j),neg_sub]

theorem quotient_continuous {n : ℕ} (x : Phase n) (ρ : Fin n → Fin n → ℝ)
    (θ : Phase n) : Continuous (quotient x ρ θ) := by
  unfold quotient
  fun_prop

theorem quotient_homogeneous {n : ℕ} (x : Phase n) (ρ : Fin n → Fin n → ℝ)
    (θ y : Phase n) (r : ℝ) : quotient x ρ θ (fun i => r*y i)=r^2*quotient x ρ θ y := by
  unfold quotient
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem exists_quotient_gap {n : ℕ} (x : Phase n) (ρ : Fin n → Fin n → ℝ)
    (θ : Phase n) (i0 : Fin n)
    (hpos : ∀ y : Phase n, y i0=0 → 0<(∑ i, (y i)^2) → 0<quotient x ρ θ y) :
    ∃ κ : ℝ, 0<κ ∧ ∀ y : Phase n, y i0=0 →
      κ*(∑ i, (y i)^2)≤quotient x ρ θ y :=
  FiniteQuadraticGap.exists_grounded_gap (quotient x ρ θ) i0
    (quotient_continuous x ρ θ) (fun r y => quotient_homogeneous x ρ θ y r) hpos

variable {n : ℕ} {F : Fin n → Type*} [∀ i, Fintype (F i)]

theorem scaled_quotient (x : Phase n) (ρ : Fin n → Fin n → ℝ) (θ : Phase n)
    (N : ℝ) (hcard : ∀ i, (Fintype.card (F i):ℝ)=N*x i) (y : Phase n) :
    Biregular.quotientForm (F:=F) (cosine θ) ρ y=N^2*quotient x ρ θ y := by
  unfold Biregular.quotientForm quotient
  simp_rw [hcard]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem scaled_coefficient (x : Phase n) (ρ : Fin n → Fin n → ℝ) (θ : Phase n)
    (N : ℝ) (hcard : ∀ i, (Fintype.card (F i):ℝ)=N*x i) (i : Fin n) :
    Biregular.coefficient (F:=F) (cosine θ) ρ i=N*coefficient x ρ θ i := by
  unfold Biregular.coefficient coefficient
  simp_rw [hcard]
  simp only [mul_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem exists_fiber_gap (x : Phase n) (ρ : Fin n → Fin n → ℝ) (θ : Phase n)
    (hx : ∀ i, 0<x i) (hsum : ∑ i,x i=1) (hρ : ∀ i j,ρ i j=ρ j i)
    (i0 : Fin n)
    (hpos : ∀ y : Phase n, y i0=0 → 0<(∑ i, (y i)^2) → 0<quotient x ρ θ y)
    (hcoef : ∀ i,0<coefficient x ρ θ i)
    {N : ℝ} (hN : 0<N) (hcard : ∀ i, (Fintype.card (F i):ℝ)=N*x i)
    (w : ∀ i j, F i → F j → ℝ) (hw : ∀ i j a b,0≤w i j a b)
    (hrow : ∀ i j a,∑ b,w i j a b=ρ i j*(Fintype.card (F j):ℝ))
    (hcol : ∀ i j b,∑ a,w i j a b=ρ i j*(Fintype.card (F i):ℝ))
    (b0 : F i0) :
    ∃ η : ℝ,0<η ∧ ∀ u : ∀ i,F i→ℝ,u i0 b0=0 →
      η*(∑ i,∑ a,(u i a)^2)≤Biregular.fiberForm w (cosine θ) u := by
  classical
  have hm : ∀ i,0<Fintype.card (F i) := by
    intro i
    have ht : (0:ℝ)<Fintype.card (F i) := by rw [hcard]; exact mul_pos hN (hx i)
    exact_mod_cast ht
  have hx1 (i : Fin n) : x i≤1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => (hx j).le) (Finset.mem_univ i)
  obtain ⟨κ,hκ,hgap⟩ := exists_quotient_gap x ρ θ i0 hpos
  obtain ⟨im,_,hmin⟩ := Finset.exists_min_image Finset.univ (coefficient x ρ θ)
    (show (Finset.univ : Finset (Fin n)).Nonempty from ⟨i0,Finset.mem_univ i0⟩)
  let ℓ := N*coefficient x ρ θ im
  have hℓ : 0<ℓ := mul_pos hN (hcoef im)
  have hcoef' (i : Fin n) : ℓ≤Biregular.coefficient (F:=F) (cosine θ) ρ i := by
    rw [scaled_coefficient x ρ θ N hcard]
    exact mul_le_mul_of_nonneg_left (hmin i (Finset.mem_univ i)) hN.le
  have hgap' (y : Phase n) (hy : y i0=0) :
      (N*κ)*(∑ i,(Fintype.card (F i):ℝ)*(y i)^2)≤
        Biregular.quotientForm (F:=F) (cosine θ) ρ y := by
    have hn : (∑ i,(Fintype.card (F i):ℝ)*(y i)^2)≤N*(∑ i,(y i)^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      rw [hcard i]
      have ht := mul_le_mul_of_nonneg_left (hx1 i) hN.le
      exact mul_le_mul_of_nonneg_right (by simpa using ht) (sq_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left hn (mul_pos hN hκ).le
    have h2 := mul_le_mul_of_nonneg_left (hgap y hy) (sq_nonneg N)
    rw [scaled_quotient x ρ θ N hcard]
    nlinarith only [h1,h2]
  let η := Biregular.fiberGap (∑ i,(Fintype.card (F i):ℝ)) (N*κ) ℓ
  have hη : 0<η := Biregular.fiberGap_pos
    (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (mul_pos hN hκ) hℓ
  refine ⟨η,hη,?_⟩
  intro u hu
  exact Biregular.fiber_grounded_gap hm w (cosine θ) ρ hw (cosine_symm θ) hρ
    hrow hcol (N*κ) ℓ (mul_pos hN hκ) hℓ hcoef' i0 hgap' u b0 hu

end KuramotoCore.RationalTemplate

#print axioms KuramotoCore.RationalTemplate.exists_quotient_gap
#print axioms KuramotoCore.RationalTemplate.exists_fiber_gap
