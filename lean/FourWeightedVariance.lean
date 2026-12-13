import TrimCenteredEnergy

open scoped BigOperators

namespace KuramotoCore.QuarterRepair

theorem weighted_shift_expansion {A : Type} [Fintype A] (ρ u : A → ℝ)
    (F M c : ℝ) (hF : (∑ a,ρ a)=F) (hM : (∑ a,ρ a*u a)=M) :
    (∑ a,ρ a*(u a-c)^2)=(∑ a,ρ a*(u a)^2)-2*c*M+c^2*F := by
  have hp (a : A) : ρ a*(u a-c)^2=ρ a*(u a)^2-2*c*(ρ a*u a)+c^2*ρ a := by ring
  simp_rw [hp,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hF,hM]

theorem weighted_shift_decomposition {A : Type} [Fintype A] (ρ u : A → ℝ)
    (F M c : ℝ) (hF : 0<F) (hs : (∑ a,ρ a)=F) (hM : (∑ a,ρ a*u a)=M) :
    (∑ a,ρ a*(u a-c)^2)=(∑ a,ρ a*(u a-M/F)^2)+(M-F*c)^2/F := by
  rw [weighted_shift_expansion ρ u F M c hs hM,
    weighted_shift_expansion ρ u F M (M/F) hs hM]
  field_simp
  ring

theorem four_shift_square_lower (A : Fin 4 → Type) [∀ l,Fintype (A l)]
    (u : (l : Fin 4) → A l → ℝ) (hzero : (∑ l,∑ a,u l a)=0) (c : ℝ) :
    (∑ l,∑ a,(u l a)^2)≤∑ l,∑ a,(u l a-c)^2 := by
  have hp (l : Fin 4) (a : A l) : (u l a-c)^2=(u l a)^2-2*c*u l a+c^2 := by ring
  have he : (∑ l,∑ a,(u l a-c)^2)=
      (∑ l,∑ a,(u l a)^2)+(∑ l,(Fintype.card (A l) : ℝ))*c^2 := by
    simp_rw [hp,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [hzero]
    simp only [mul_zero,sub_zero,← Finset.sum_mul]
  rw [he]
  have hcard : 0≤∑ l,(Fintype.card (A l) : ℝ) :=
    Finset.sum_nonneg (fun l _ => Nat.cast_nonneg _)
  linarith only [mul_nonneg hcard (sq_nonneg c)]

theorem four_weighted_shift_lower (A : Fin 4 → Type) [∀ l,Fintype (A l)]
    (ρ u : (l : Fin 4) → A l → ℝ) (d : ℝ) (hd : 0≤d)
    (hρ : ∀ l a,d≤ρ l a) (hzero : (∑ l,∑ a,u l a)=0) (c : ℝ) :
    d*(∑ l,∑ a,(u l a)^2)≤∑ l,∑ a,ρ l a*(u l a-c)^2 := by
  have hplain := mul_le_mul_of_nonneg_left (four_shift_square_lower A u hzero c) hd
  have hweight : d*(∑ l,∑ a,(u l a-c)^2)≤∑ l,∑ a,ρ l a*(u l a-c)^2 := by
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l _hl
    exact Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_right (hρ l a) (sq_nonneg _))
  exact hplain.trans hweight

/-- Approximate agreement of equal-mass weighted means preserves the total
centered profile energy, with an explicit quadratic mean-error penalty. -/
theorem four_weighted_centered_energy_lower (A : Fin 4 → Type) [∀ l,Fintype (A l)]
    (ρ u : (l : Fin 4) → A l → ℝ) (M : Fin 4 → ℝ) (F d E : ℝ)
    (hF : 0<F) (hd : 0≤d) (hE : 0≤E)
    (hρ : ∀ l a,d≤ρ l a) (hzero : (∑ l,∑ a,u l a)=0)
    (hs : ∀ l,(∑ a,ρ l a)=F) (hM : ∀ l,(∑ a,ρ l a*u l a)=M l)
    (hmean : ∀ l,|M l-M 0|≤E) :
    d*(∑ l,∑ a,(u l a)^2)-4*E^2/F≤
      ∑ l,∑ a,ρ l a*(u l a-M l/F)^2 := by
  have hbase := four_weighted_shift_lower A ρ u d hd hρ hzero (M 0/F)
  have he (l : Fin 4) : (∑ a,ρ l a*(u l a-M 0/F)^2)=
      (∑ a,ρ l a*(u l a-M l/F)^2)+(M l-M 0)^2/F := by
    have hh := weighted_shift_decomposition (ρ l) (u l) F (M l) (M 0/F) hF (hs l) (hM l)
    rw [mul_div_cancel₀ (M 0) hF.ne'] at hh
    exact hh
  simp_rw [he,Finset.sum_add_distrib] at hbase
  have herr : (∑ l,(M l-M 0)^2/F)≤4*E^2/F := by
    calc
      _ ≤ ∑ _l : Fin 4,E^2/F := by
        apply Finset.sum_le_sum
        intro l _hl
        have hh := (sq_le_sq₀ (abs_nonneg (M l-M 0)) hE).mpr (hmean l)
        simp only [sq_abs] at hh
        exact div_le_div_of_nonneg_right hh hF.le
      _ = _ := by simp; ring
  linarith only [hbase,herr]

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.four_weighted_centered_energy_lower
