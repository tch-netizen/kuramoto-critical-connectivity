import QuarterAffineBudgets

open scoped BigOperators

namespace KuramotoCore.QuarterRepair

theorem typed_parent_neighbor_caps (A : Fin 4 → Type) [∀ l,Fintype (A l)]
    (V : (l : Fin 4) → A l → A (l+1) → ℝ) (ρ : (l : Fin 4) → A l → ℝ)
    (hV0 : ∀ l a b,0≤V l a b) (hV1 : ∀ l a b,V l a b≤1)
    (hrow : ∀ l a,(∑ b,V l a b)=ρ l a)
    (hcol : ∀ l b,(∑ a,V l a b)=ρ (l+1) b) :
    ∀ l a,0≤ρ l a ∧ ρ l a≤min (Fintype.card (A (l+1)) : ℝ) (Fintype.card (A (l+3)) : ℝ) := by
  have hnext (l : Fin 4) (a : A l) : ρ l a≤(Fintype.card (A (l+1)) : ℝ) := by
    rw [← hrow l a]
    calc
      _≤∑ _b : A (l+1),(1 : ℝ) := Finset.sum_le_sum (fun b _ => hV1 l a b)
      _=_ := by simp
  have hprevnext (l : Fin 4) (b : A (l+1)) : ρ (l+1) b≤(Fintype.card (A l) : ℝ) := by
    rw [← hcol l b]
    calc
      _≤∑ _a : A l,(1 : ℝ) := Finset.sum_le_sum (fun a _ => hV1 l a b)
      _=_ := by simp
  have hprev (l : Fin 4) (a : A l) : ρ l a≤(Fintype.card (A (l+3)) : ℝ) := by
    fin_cases l
    · exact hprevnext 3 a
    · exact hprevnext 0 a
    · exact hprevnext 1 a
    · exact hprevnext 2 a
  intro l a
  constructor
  · rw [← hrow l a]
    exact Finset.sum_nonneg (fun b _ => hV0 l a b)
  · exact le_min (hnext l a) (hprev l a)

theorem positive_part_degree_floor (N S μ ρ : ℝ) (hρ : 0≤ρ) (hfloor : μ*N-S≤2*ρ) :
    max 0 ((μ*N-S)/2)≤ρ := by
  exact max_le hρ (by linarith only [hfloor])

theorem normalized_positive_part_floor (N S μ : ℝ) (hN : 0<N) :
    (μ-S/N)/2≤max 0 ((μ*N-S)/2)/N := by
  have he : (μ-S/N)/2=((μ*N-S)/2)/N := by
    field_simp
    left
    ring
  rw [he]
  exact div_le_div_of_nonneg_right (le_max_right _ _) hN.le

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.typed_parent_neighbor_caps
