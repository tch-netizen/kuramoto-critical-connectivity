import RationalTemplateGap

open scoped BigOperators

namespace KuramotoCore.RationalTemplate

def crossDensity {n : ℕ} (P : Fin n → Fin n → ℚ) (i j : Fin n) : ℚ :=
  if i=j then 0 else P i j

theorem crossDensity_nonneg {n : ℕ} (P : Fin n → Fin n → ℚ)
    (hP : ∀ i j,0≤P i j) (i j : Fin n) : 0≤crossDensity P i j := by
  unfold crossDensity
  split_ifs <;> simp_all

theorem crossDensity_le_one {n : ℕ} (P : Fin n → Fin n → ℚ)
    (hP : ∀ i j,P i j≤1) (i j : Fin n) : crossDensity P i j≤1 := by
  unfold crossDensity
  split_ifs <;> simp_all

theorem crossDensity_symm {n : ℕ} (P : Fin n → Fin n → ℚ)
    (hP : ∀ i j,P i j=P j i) (i j : Fin n) : crossDensity P i j=crossDensity P j i := by
  by_cases h : i=j
  · subst j; rfl
  · simp only [crossDensity,if_neg h,if_neg (Ne.symm h),hP]

theorem crossDensity_diag {n : ℕ} (P : Fin n → Fin n → ℚ) (i : Fin n) :
    crossDensity P i i=0 := by simp [crossDensity]

theorem cross_stationarity {n : ℕ} (x : Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (θ : Phase n) (i : Fin n) :
    (∑ j,(crossDensity P i j:ℝ)*(x j:ℝ)*Real.sin (θ i-θ j))=
      ∑ j,(P i j:ℝ)*(x j:ℝ)*Real.sin (θ i-θ j) := by
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : i=j
  · subst j; simp
  · simp [crossDensity,h]

theorem cross_quotient {n : ℕ} (x : Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (θ y : Phase n) :
    quotient (fun i => (x i:ℝ)) (fun i j => (crossDensity P i j:ℝ)) θ y=
      quotient (fun i => (x i:ℝ)) (fun i j => (P i j:ℝ)) θ y := by
  unfold quotient
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : i=j
  · subst j; simp
  · simp [crossDensity,h]

theorem cross_coefficient {n : ℕ} (x : Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (θ : Phase n) (i : Fin n) :
    coefficient (fun i => (x i:ℝ)) (fun i j => (crossDensity P i j:ℝ)) θ i=
      coefficient (fun i => (x i:ℝ)) (fun i j => (P i j:ℝ)) θ i := by
  unfold coefficient
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : i=j
  · subst j; simp [cosine]
  · simp [crossDensity,h]

theorem cross_degree {n : ℕ} (x : Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hP : ∀ i,P i i=1) (i : Fin n) :
    (x i:ℝ)+(∑ j,(crossDensity P i j:ℝ)*(x j:ℝ))=
      ∑ j,(P i j:ℝ)*(x j:ℝ) := by
  calc
    _ = ∑ j,((if i=j then (x i:ℝ) else 0)+(crossDensity P i j:ℝ)*(x j:ℝ)) := by
      rw [Finset.sum_add_distrib]
      simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h : i=j
      · subst j; simp [crossDensity,hP]
      · simp [crossDensity,h]

end KuramotoCore.RationalTemplate

#print axioms KuramotoCore.RationalTemplate.cross_quotient
#print axioms KuramotoCore.RationalTemplate.cross_coefficient
#print axioms KuramotoCore.RationalTemplate.cross_degree
