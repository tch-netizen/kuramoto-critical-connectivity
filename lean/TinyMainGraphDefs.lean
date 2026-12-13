import TinyMainLabelBounds
import MissingNeighbors

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.TinyTrial

def sameSquares {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4) (t : Phase n) : ℝ :=
  ∑ a ∈ B, ∑ b ∈ B, if j a=j b then (t a-t b)^2 else 0

def adjacentSquares {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4) (t : Phase n) : ℝ :=
  ∑ a ∈ B, ∑ b ∈ B, if adjacent (j a) (j b) then (t a-t b)^2 else 0

def edgeAdjacentSquares {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (t : Phase n) : ℝ :=
  ∑ a ∈ B, ∑ b ∈ B, if adjacent (j a) (j b) then edge G a b*(t a-t b)^2 else 0

def missingAdjacentSquares {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (t : Phase n) : ℝ :=
  ∑ a ∈ B, ∑ b ∈ B, if adjacent (j a) (j b) then (1-edge G a b)*(t a-t b)^2 else 0

def oppositeCount {n : ℕ} (G : Graph n) (B : Finset (Fin n)) (j : Fin n → Fin 4) : ℝ :=
  ∑ a ∈ B, ∑ b ∈ B, if j b=j a+2 then edge G a b else 0

theorem edgeAdjacent_eq_sub_missing {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (t : Phase n) :
    edgeAdjacentSquares G B j t=adjacentSquares B j t-missingAdjacentSquares G B j t := by
  unfold edgeAdjacentSquares adjacentSquares missingAdjacentSquares
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b hb
  split_ifs <;> ring

theorem oppositeCount_nonneg {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n → Fin 4) : 0 ≤ oppositeCount G B j := by
  unfold oppositeCount
  apply Finset.sum_nonneg
  intro a ha
  apply Finset.sum_nonneg
  intro b hb
  split_ifs
  · exact edge_nonneg G a b
  · norm_num

end KuramotoCore.Round12.TinyTrial

end

#print axioms KuramotoCore.Round12.TinyTrial.edgeAdjacent_eq_sub_missing
