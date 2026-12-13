import TinyMainGraphDefs

open scoped BigOperators

namespace KuramotoCore.Round12.TinyTrial

theorem sum_by_group {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4) (f : Fin n → ℝ) :
    (∑ l : Fin 4, ∑ a ∈ group B j l, f a) = ∑ a ∈ B, f a :=
  Finset.sum_fiberwise B j f

private theorem cross_square_sum {n : ℕ} (S T : Finset (Fin n)) (t : Phase n) :
    (∑ a ∈ S, ∑ b ∈ T, (t a-t b)^2) =
      (T.card:ℝ)*(∑ a ∈ S, (t a)^2)+(S.card:ℝ)*(∑ b ∈ T, (t b)^2)-
        2*(∑ a ∈ S, t a)*(∑ b ∈ T, t b) := by
  have he (a b : Fin n) : (t a-t b)^2=(t a)^2+(t b)^2-2*t a*t b := by ring
  simp_rw [he]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul,← Finset.sum_mul]

theorem sameSquares_upper {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4) (t : Phase n)
    (hc : ∀ l, ((group B j l).card:ℝ) ≤ (251/1000:ℝ)*(n:ℝ)) :
    sameSquares B j t ≤ (251/500:ℝ)*(n:ℝ)*variance B t := by
  classical
  have he : sameSquares B j t = ∑ l : Fin 4,
      (∑ a ∈ group B j l, ∑ b ∈ group B j l, (t a-t b)^2) := by
    unfold sameSquares
    rw [← Finset.sum_fiberwise B j]
    apply Finset.sum_congr rfl
    intro l hl
    apply Finset.sum_congr rfl
    intro a ha
    have hja := (Finset.mem_filter.mp ha).2
    rw [group,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b hb
    simp only [hja,eq_comm]
  rw [he]
  calc
    _ ≤ ∑ l : Fin 4, (251/500:ℝ)*(n:ℝ)*(∑ a ∈ group B j l, (t a)^2) := by
      apply Finset.sum_le_sum
      intro l hl
      rw [cross_square_sum]
      have hV : 0 ≤ ∑ a ∈ group B j l, (t a)^2 := Finset.sum_nonneg (fun a _ => sq_nonneg _)
      have hm := mul_le_mul_of_nonneg_right (hc l) hV
      nlinarith only [hm,sq_nonneg (∑ a ∈ group B j l, t a)]
    _ = _ := by rw [← Finset.mul_sum,sum_by_group]; rfl

private theorem grouped_pair_sum {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4)
    (f : Fin 4 → Fin 4 → Fin n → Fin n → ℝ) :
    (∑ a ∈ B, ∑ b ∈ B, f (j a) (j b) a b) =
      ∑ l : Fin 4, ∑ k : Fin 4, ∑ a ∈ group B j l, ∑ b ∈ group B j k, f l k a b := by
  classical
  rw [← Finset.sum_fiberwise B j]
  apply Finset.sum_congr rfl
  intro l hl
  have hi (a : Fin n) : (∑ b ∈ B, f (j a) (j b) a b) =
      ∑ k : Fin 4, ∑ b ∈ group B j k, f (j a) (j b) a b :=
    (sum_by_group B j (fun b => f (j a) (j b) a b)).symm
  simp_rw [hi]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [(Finset.mem_filter.mp ha).2,(Finset.mem_filter.mp hb).2]

theorem adjacentSquares_lower {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4) (t : Phase n)
    (hcenter : (∑ a ∈ B, t a)=0)
    (hc : ∀ l, (249/1000:ℝ)*(n:ℝ) ≤ ((group B j l).card:ℝ)) :
    (249/250:ℝ)*(n:ℝ)*variance B t ≤ adjacentSquares B j t := by
  classical
  let X := fun l => ((group B j l).card:ℝ)
  let V := fun l => ∑ a ∈ group B j l, (t a)^2
  let T := fun l => ∑ a ∈ group B j l, t a
  have hV (l : Fin 4) : 0 ≤ V l := Finset.sum_nonneg (fun a _ => sq_nonneg _)
  have hsumV : (∑ l : Fin 4, V l)=variance B t := sum_by_group B j _
  have hsumT : (∑ l : Fin 4, T l)=0 := by rw [sum_by_group,hcenter]
  have he : adjacentSquares B j t = ∑ l : Fin 4, ∑ k : Fin 4,
      if adjacent l k then X k*V l+X l*V k-2*T l*T k else 0 := by
    unfold adjacentSquares
    rw [grouped_pair_sum B j (fun l k a b => if adjacent l k then (t a-t b)^2 else 0)]
    apply Finset.sum_congr rfl
    intro l hl
    apply Finset.sum_congr rfl
    intro k hk
    by_cases ha : adjacent l k
    · simp only [ha,if_true]
      exact cross_square_sum _ _ t
    · simp only [ha,if_false,Finset.sum_const_zero]
  have he' : adjacentSquares B j t =
      2*((X 1+X 3)*(V 0+V 2)+(X 0+X 2)*(V 1+V 3))-4*(T 0+T 2)*(T 1+T 3) := by
    rw [he]
    have h3 : (Fin.succ (2:Fin 3):Fin 4)=3 := by decide
    norm_num [Fin.sum_univ_succ,adjacent]
    rw [h3]
    ring
  have hTc : T 0+T 1+T 2+T 3=0 := by
    simpa [Fin.sum_univ_succ,add_assoc] using hsumT
  have hVc : variance B t=V 0+V 1+V 2+V 3 := by
    simpa [Fin.sum_univ_succ,add_assoc] using hsumV.symm
  have hEven : (249/500:ℝ)*(n:ℝ) ≤ X 0+X 2 := by linarith only [hc 0,hc 2]
  have hOdd : (249/500:ℝ)*(n:ℝ) ≤ X 1+X 3 := by linarith only [hc 1,hc 3]
  have hEv := mul_le_mul_of_nonneg_right hEven (add_nonneg (hV 1) (hV 3))
  have hOd := mul_le_mul_of_nonneg_right hOdd (add_nonneg (hV 0) (hV 2))
  have hTprod : 0 ≤ -(T 0+T 2)*(T 1+T 3) := by
    have ht : T 1+T 3=-(T 0+T 2) := by linarith only [hTc]
    rw [ht]
    nlinarith only [sq_nonneg (T 0+T 2)]
  rw [he',hVc]
  nlinarith only [hEv,hOd,hTprod]

end KuramotoCore.Round12.TinyTrial

#print axioms KuramotoCore.Round12.TinyTrial.sameSquares_upper
#print axioms KuramotoCore.Round12.TinyTrial.adjacentSquares_lower
