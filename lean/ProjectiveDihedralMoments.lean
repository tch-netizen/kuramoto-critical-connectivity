import ProjectiveDihedralBasics

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.Projective

open QuarterCenter ProjectiveMoments

theorem rotate_quarterSet {n : ℕ} (j : Fin n → Fin 4) (q r : Fin 4) :
    quarterSet (rotateLabel j q) r=quarterSet j (r+q) := by
  ext i
  simp only [quarterSet,rotateLabel,Finset.mem_filter,Finset.mem_univ,true_and,sub_eq_iff_eq_add]

theorem reflect_quarterSet {n : ℕ} (j : Fin n → Fin 4) (r : Fin 4) :
    quarterSet (fun i=>-j i) r=quarterSet j (-r) := by
  ext i
  simp only [quarterSet,Finset.mem_filter,Finset.mem_univ,true_and,neg_eq_iff_eq_neg]

theorem rotate_groupMoment {n : ℕ} (θ : Phase n) (φ : ℝ) (j : Fin n → Fin 4)
    (q r : Fin 4) (k : ℕ) :
    groupMoment (rotateLabel j q) (c (rotatePhase θ φ q) 0)
      (coordinate (rotatePhase θ φ q) 0 (rotateLabel j q)) r k=
    groupMoment j (c θ φ) (coordinate θ φ j) (r+q) k := by
  simp only [groupMoment,moment,rotate_quarterSet,rotate_c,rotate_coordinate]

theorem reflect_groupMoment {n : ℕ} (θ : Phase n) (j : Fin n → Fin 4) (r : Fin 4) (k : ℕ) :
    groupMoment (fun i=>-j i) (c (fun i=>-θ i) 0)
      (coordinate (fun i=>-θ i) 0 (fun i=>-j i)) r k=
      (-1:ℝ)^k*groupMoment j (c θ 0) (coordinate θ 0 j) (-r) k := by
  simp only [groupMoment,moment,reflect_quarterSet,reflect_c,reflect_coordinate]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [neg_pow]
  ring

theorem fin4_sum_rotate (f : Fin 4 → ℝ) (q : Fin 4) :
    (∑ r,f (r+q))=∑ r,f r := by
  have h0 (r : Fin 4) : r+0=r := add_zero r
  have h1 (r : Fin 4) : r+1=![1,2,3,0] r := by fin_cases r <;> decide
  have h2 (r : Fin 4) : r+2=![2,3,0,1] r := by fin_cases r <;> decide
  have h3 (r : Fin 4) : r+3=![3,0,1,2] r := by fin_cases r <;> decide
  fin_cases q <;> simp [fin4_sum,h0,h1,h2,h3] <;> ring

theorem fin4_sum_reflect (f : Fin 4 → ℝ) : (∑ r,f (-r))=∑ r,f r := by
  have hn (r : Fin 4) : -r=![0,3,2,1] r := by fin_cases r <;> decide
  simp [fin4_sum,hn]
  ring

theorem rotate_variance {n : ℕ} (θ : Phase n) (φ : ℝ) (q : Fin 4) :
    V (rotatePhase θ φ q) 0=V θ φ := by
  simp only [V,rotate_c]

theorem reflect_variance {n : ℕ} (θ : Phase n) : V (fun i=>-θ i) 0=V θ 0 := by
  simp only [V,reflect_c]

theorem rotate_centered {n : ℕ} (θ : Phase n) (φ : ℝ) (j : Fin n → Fin 4) (q : Fin 4)
    (hc : (∑ r,groupMoment j (c θ φ) (coordinate θ φ j) r 1)=0) :
    (∑ r,groupMoment (rotateLabel j q) (c (rotatePhase θ φ q) 0)
      (coordinate (rotatePhase θ φ q) 0 (rotateLabel j q)) r 1)=0 := by
  simp only [rotate_groupMoment]
  rw [fin4_sum_rotate (fun r=>groupMoment j (c θ φ) (coordinate θ φ j) r 1),hc]

theorem reflect_centered {n : ℕ} (θ : Phase n) (j : Fin n → Fin 4)
    (hc : (∑ r,groupMoment j (c θ 0) (coordinate θ 0 j) r 1)=0) :
    (∑ r,groupMoment (fun i=>-j i) (c (fun i=>-θ i) 0)
      (coordinate (fun i=>-θ i) 0 (fun i=>-j i)) r 1)=0 := by
  simp only [reflect_groupMoment,pow_one,← Finset.mul_sum]
  rw [fin4_sum_reflect (fun r=>groupMoment j (c θ 0) (coordinate θ 0 j) r 1),hc,mul_zero]

end KuramotoCore.Round12.Projective

end

#print axioms KuramotoCore.Round12.Projective.rotate_groupMoment
#print axioms KuramotoCore.Round12.Projective.reflect_groupMoment
#print axioms KuramotoCore.Round12.Projective.rotate_centered
#print axioms KuramotoCore.Round12.Projective.reflect_centered
