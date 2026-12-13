import NearQuarterParentGeometry

open scoped BigOperators

namespace KuramotoCore.QuarterRepair

theorem four_mass_pair_le (X : Fin 4 → ℝ) (N : ℝ) (hX : ∀ l,0≤X l)
    (hsum : (∑ l,X l)=N) (i j : Fin 4) (hij : i≠j) : X i+X j≤N := by
  classical
  have hh : (∑ k ∈ ({i,j} : Finset (Fin 4)),X k)≤∑ k,X k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun k _ _ => hX k)
  simpa [hij,hsum] using hh

private theorem single_support_of_zero (X : Fin 4 → ℝ) (N : ℝ)
    (hX : ∀ l,0≤X l) (hsum : (∑ l,X l)=N) (hzero : X 0=0)
    (hb : ∀ l,0<X l → (X (l+1)=0 ∨ X (l+3)=0) → N/2<X l) :
    ∃ l,∀ k,k≠l → X k=0 := by
  have hb1 : 0<X 1 → N/2<X 1 := by
    intro h
    apply hb 1 h
    right
    change X 0=0
    exact hzero
  have hb3 : 0<X 3 → N/2<X 3 := by
    intro h
    apply hb 3 h
    left
    change X 0=0
    exact hzero
  by_cases h1 : X 1=0
  · by_cases h3 : X 3=0
    · refine ⟨2,?_⟩
      intro k hk
      fin_cases k <;> simp_all
    · have hp3 : 0<X 3 := lt_of_le_of_ne (hX 3) (Ne.symm h3)
      have h2 : X 2=0 := by
        by_contra hn
        have hp2 : 0<X 2 := lt_of_le_of_ne (hX 2) (Ne.symm hn)
        have hb2 := hb 2 hp2 (Or.inr (show X (2+3)=0 from h1))
        have hp := four_mass_pair_le X N hX hsum 2 3 (by decide)
        linarith only [hb2,hb3 hp3,hp]
      refine ⟨3,?_⟩
      intro k hk
      fin_cases k <;> simp_all
  · have hp1 : 0<X 1 := lt_of_le_of_ne (hX 1) (Ne.symm h1)
    have h3 : X 3=0 := by
      by_contra hn
      have hp3 : 0<X 3 := lt_of_le_of_ne (hX 3) (Ne.symm hn)
      have hp := four_mass_pair_le X N hX hsum 1 3 (by decide)
      linarith only [hb1 hp1,hb3 hp3,hp]
    have h2 : X 2=0 := by
      by_contra hn
      have hp2 : 0<X 2 := lt_of_le_of_ne (hX 2) (Ne.symm hn)
      have hb2 := hb 2 hp2 (Or.inl (show X (2+1)=0 from h3))
      have hp := four_mass_pair_le X N hX hsum 1 2 (by decide)
      linarith only [hb1 hp1,hb2,hp]
    refine ⟨1,?_⟩
    intro k hk
    fin_cases k <;> simp_all

/-- A dense balanced cycle cannot have a proper support with two or more
nonempty quarters: every boundary quarter would exceed half the total mass. -/
theorem four_mass_support_dichotomy (X : Fin 4 → ℝ) (N : ℝ)
    (hX : ∀ l,0≤X l) (hsum : (∑ l,X l)=N)
    (hb : ∀ l,0<X l → (X (l+1)=0 ∨ X (l+3)=0) → N/2<X l) :
    (∀ l,0<X l) ∨ ∃ l,∀ k,k≠l → X k=0 := by
  classical
  by_cases hp : ∀ l,0<X l
  · exact Or.inl hp
  · right
    push_neg at hp
    obtain ⟨l,hl⟩ := hp
    have hz : X l=0 := le_antisymm hl (hX l)
    let Y := fun k : Fin 4 => X (l+k)
    have hY : ∀ k,0≤Y k := fun k => hX (l+k)
    have hYsum : (∑ k,Y k)=N := by
      calc
        _ = ∑ k,X k := Equiv.sum_comp (Equiv.addLeft l) X
        _ = _ := hsum
    have hYzero : Y 0=0 := by simpa only [Y,add_zero] using hz
    have hYb : ∀ k,0<Y k → (Y (k+1)=0 ∨ Y (k+3)=0) → N/2<Y k := by
      intro k hk he
      apply hb (l+k) hk
      simpa only [Y,add_assoc] using he
    obtain ⟨k,hk⟩ := single_support_of_zero Y N hY hYsum hYzero hYb
    refine ⟨l+k,?_⟩
    intro a ha
    have hne : (Equiv.addLeft l).symm a≠k := by
      intro he
      have hh := congrArg (Equiv.addLeft l) he
      exact ha (by simpa using hh)
    have hh := hk ((Equiv.addLeft l).symm a) hne
    change X ((Equiv.addLeft l) ((Equiv.addLeft l).symm a))=0 at hh
    simpa only [Equiv.apply_symm_apply] using hh

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.four_mass_support_dichotomy
