import ProjectiveTrial
import StrayWeights

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.Projective

def closedEdge {n : ℕ} (G : Graph n) (i l : Fin n) : ℝ :=
  if i=l then 1 else TinyTrial.edge G i l

theorem closedEdge_nonneg {n : ℕ} (G : Graph n) (i l : Fin n) :
    0 ≤ closedEdge G i l := by
  unfold closedEdge
  split_ifs
  · norm_num
  · exact TinyTrial.edge_nonneg G i l

theorem closedEdge_le_one {n : ℕ} (G : Graph n) (i l : Fin n) :
    closedEdge G i l ≤ 1 := by
  unfold closedEdge
  split_ifs
  · rfl
  · exact TinyTrial.edge_le_one G i l

theorem closedEdge_symm {n : ℕ} (G : Graph n) (i l : Fin n) :
    closedEdge G i l = closedEdge G l i := by
  by_cases hi : i=l
  · subst l
    rfl
  · simp [closedEdge,hi,Ne.symm hi,TinyTrial.edge_symm]

theorem closedEdge_eq_diag_add {n : ℕ} (G : Graph n) (i l : Fin n) :
    closedEdge G i l = (if i=l then 1 else 0) + TinyTrial.edge G i l := by
  by_cases hi : i=l
  · subst l
    simp [closedEdge,TinyTrial.edge]
  · simp [closedEdge,hi]

theorem sum_closedEdge_eq_degree {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    (i : Fin n) : (∑ l, closedEdge G i l) = (G.degree i : ℝ)+1 := by
  simp_rw [closedEdge_eq_diag_add,Finset.sum_add_distrib]
  rw [TinyTrial.sum_edge_eq_degree]
  simp [add_comm]

theorem closedEdge_capacity {n : ℕ} (G : Graph n) (S : Finset (Fin n)) (i : Fin n) :
    (∑ l ∈ S, closedEdge G i l) ≤ (S.card : ℝ) := by
  calc
    _ ≤ ∑ _ ∈ S, (1 : ℝ) := Finset.sum_le_sum (fun l _ => closedEdge_le_one G i l)
    _ = _ := by simp

theorem closedEdge_sum_eq_edge {n : ℕ} (G : Graph n)
    (f : Fin n → Fin n → ℝ) (hdiag : ∀ i, f i i=0) :
    (∑ i, ∑ l, closedEdge G i l*f i l) = (∑ i, ∑ l, TinyTrial.edge G i l*f i l) := by
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro l hl
  by_cases he : i=l
  · subst l
    simp [hdiag]
  · simp [closedEdge,he]

theorem localMinimum_closed_numerator_sum_eq {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (φ : ℝ) (j : Fin n → Fin 4)
    (hselected : ∀ i, Real.cos (offset θ φ j i) = QuarterCenter.c θ φ i) (k : ℝ) :
    (∑ i, ∑ l, closedEdge G i l * QuarterCenter.c θ φ i * QuarterCenter.c θ φ l *
      numerator (j i) (j l) k (coordinate θ φ j i) (coordinate θ φ j l)) =
      2*form G θ j (coordinate θ φ j) := by
  have he := closedEdge_sum_eq_edge G
    (fun i l => QuarterCenter.c θ φ i*QuarterCenter.c θ φ l*
      numerator (j i) (j l) k (coordinate θ φ j i) (coordinate θ φ j l))
    (fun i => by dsimp only; rw [same_numerator]; ring)
  simp only [← mul_assoc] at he
  rw [he]
  exact localMinimum_numerator_sum_eq G h φ j hselected k

theorem closed_degree_of_connectivity {n : ℕ} (hn : 2 ≤ n) (G : Graph n)
    [DecidableRel G.Adj] (μ : ℝ) (hμ : μ ≤ 1)
    (hG : μ ≤ connectivity G) (i : Fin n) :
    μ*(n : ℝ) ≤ (G.degree i : ℝ)+1 := by
  have hden : (0 : ℝ) < ((n-1 : ℕ) : ℝ) := by exact_mod_cast (show 0<n-1 by omega)
  have hm := (le_div_iff₀ hden).mp hG
  have hiNat : minimumDegree G ≤ G.degree i := by
    unfold minimumDegree
    convert G.minDegree_le_degree i
  have hi : (minimumDegree G : ℝ) ≤ (G.degree i : ℝ) := by exact_mod_cast hiNat
  simp only [connectivity,Nat.cast_sub (by omega : 1≤n),Nat.cast_one] at hm
  nlinarith only [hm,hi,hμ]

end KuramotoCore.Round12.Projective

end

#print axioms KuramotoCore.Round12.Projective.localMinimum_closed_numerator_sum_eq
#print axioms KuramotoCore.Round12.Projective.closed_degree_of_connectivity
