import WeakMainMask
import WeakMassTrim

open scoped BigOperators
namespace KuramotoCore.QuarterRepair
open Round12.TinyTrial QuarterKernel Round12.PhysicalDual Round12.WeakStray


theorem masked_profile_test {n : ℕ} (B R : Finset (Fin n)) (hRB : R⊆B)
    (j : Fin n→Fin 4) (t : Phase n) (p : Fin 4→ℝ) :
    quarterProfileTest R j (zeroExtension B t) p=quarterProfileTest R j t p := by
  have hmean (l : Fin 4) : quarterMean R j (zeroExtension B t) l=quarterMean R j t l := by
    unfold quarterMean
    apply congrArg finiteMean
    funext a
    have ha : a.val∈B := hRB (Finset.mem_filter.mp a.property).1
    simp [zeroExtension,ha]
  funext i
  by_cases hi : i∈R
  · simp only [quarterProfileTest,if_pos hi,quarterProfile,hmean,zeroExtension,if_pos (hRB hi)]
  · simp [quarterProfileTest,hi]

theorem masked_retained_row {n : ℕ} (G : Graph n) (B : Finset (Fin n)) (j : Fin n→Fin 4)
    (ε : ℝ) (hε : 0≤ε) (a : Fin n) (ha : a∈weakRetained G B j ε) :
    fullOppositeRow (mainMask G B) j a≤2*ε*(n : ℝ) := by
  have hm : fullOppositeRow (mainMask G B) j a≤fullOppositeRow G j a := by
    apply Finset.sum_le_sum
    intro b _
    by_cases he : j b=j a+2
    · simp only [if_pos he]
      exact mainMask_edge_le G B a b
    · simp [he]
  exact hm.trans ((weakRetained_row G B j ε a ha).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)))

theorem masked_retained_bounds {n : ℕ} (G : Graph n) (B R : Finset (Fin n)) (hRB : R⊆B)
    (j : Fin n→Fin 4) (ε : ℝ) (hε : 0≤ε)
    (V : (l : Fin 4) → retainedQuarterVertices R j l →
      retainedQuarterVertices R j (l+1) → ℝ)
    (hV : ∀ l a b,0≤V l a b ∧ V l a b≤edge G a.val b.val ∧
      (1-48000*ε)*edge G a.val b.val≤V l a b) :
    ∀ l a b,0≤V l a b ∧ V l a b≤edge (mainMask G B) a.val b.val ∧
      (1-48000*(2*ε))*edge (mainMask G B) a.val b.val≤V l a b := by
  intro l a b
  have ha : a.val∈B := hRB (Finset.mem_filter.mp a.property).1
  have hb : b.val∈B := hRB (Finset.mem_filter.mp b.property).1
  rw [mainMask_edge,if_pos ha,if_pos hb]
  obtain ⟨hp,hg,hl⟩ := hV l a b
  exact ⟨hp,hg,le_trans (mul_le_mul_of_nonneg_right (by linarith)
    (edge_nonneg G a.val b.val)) hl⟩

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.masked_retained_bounds
