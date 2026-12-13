import SectorSplit
import SectorCover

noncomputable section
namespace KuramotoCore.Round12.SectorTrial
open Current

def Eight (D x y z : ℝ) :=
  Tetra B (H₁ D) R (E D) x y z ∨
  Tetra R (H₁ D) (M D) (E D) x y z ∨
  Tetra B (H₂ D) R (E D) x y z ∨
  Tetra R (H₂ D) (M D) (E D) x y z ∨
  Tetra B (H₁ D) S (P D) x y z ∨
  Tetra S (H₁ D) (E D) (P D) x y z ∨
  Tetra (H₁ D) (E D) (P D) (U D) x y z ∨
  Tetra (E D) (P D) (U D) (V D) x y z

theorem eight_of_cells {D x y z : ℝ} (hd : 0≤D) (hc : Cells D x y z) :
    Eight D x y z := by
  unfold Eight
  rcases hc with h|h|h|h|h
  · exact (h.split (split_R hd)).imp_right Or.inl
  · exact Or.inr (Or.inr ((h.split (split_R hd)).imp_right Or.inl))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ((h.split (split_S hd)).imp_right Or.inl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))

end KuramotoCore.Round12.SectorTrial
end

#print axioms KuramotoCore.Round12.SectorTrial.eight_of_cells
