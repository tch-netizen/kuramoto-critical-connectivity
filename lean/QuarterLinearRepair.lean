import QuarterRepairCouplingEnergy

open scoped BigOperators

namespace KuramotoCore.QuarterRepair

open Round12.TinyTrial QuarterKernel

theorem cosine_soft_coefficient_le (a b : Fin 4) :
    |QuarterSupport.pairSin a b*(QuarterSupport.quarterCos a-QuarterSupport.quarterCos b)|≤1 := by
  fin_cases a <;> fin_cases b <;> norm_num [QuarterSupport.pairSin,
    QuarterSupport.quarterCos,QuarterSupport.quarterSin]

theorem sine_soft_coefficient_le (a b : Fin 4) :
    |QuarterSupport.pairSin a b*(QuarterSupport.quarterSin a-QuarterSupport.quarterSin b)|≤1 := by
  fin_cases a <;> fin_cases b <;> norm_num [QuarterSupport.pairSin,
    QuarterSupport.quarterCos,QuarterSupport.quarterSin]

theorem soft_linear_row_repair_bound {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (u : Phase n) (s : Fin 4 → ℝ)
    (hs : ∀ a b,|QuarterSupport.pairSin a b*(s a-s b)|≤1)
    (W : Fin n → Fin n → ℝ) (ε L : ℝ) (hε : 0≤ε) (hL : 0≤L)
    (hW : ∀ a∈B,∀ b∈B,W a b≤edge G a b)
    (hretain : ∀ a∈B,∀ b∈B,(1-L*ε)*edge G a b≤W a b)
    (houtside : ∀ a∈B,∀ b,b∉B→W a b=0) (a : Fin n) (ha : a∈B) :
    |softLinearRow (edge G) j u s a-softLinearRow W j u s a|≤
      L*ε*((n : ℝ)*|u a|+∑ b,|u b|)+((outside B).card : ℝ)*|u a|+
        ∑ b∈outside B,|u b| := by
  classical
  let K := fun b => (edge G a b-W a b)*(QuarterSupport.pairSin (j a) (j b)*(s (j a)-s (j b)))
  have hKe (b : Fin n) (hb : b∈B) : |K b|≤L*ε := by
    have hd0 : 0≤edge G a b-W a b := sub_nonneg.mpr (hW a ha b hb)
    have hd : edge G a b-W a b≤L*ε := by
      have hm := mul_le_mul_of_nonneg_left (edge_le_one G a b) (show 0≤L*ε by positivity)
      nlinarith only [hretain a ha b hb,hm]
    dsimp [K]
    rw [abs_mul,abs_of_nonneg hd0]
    exact (mul_le_mul_of_nonneg_left (hs (j a) (j b)) hd0).trans (by simpa using hd)
  have hKo (b : Fin n) (hb : b∈outside B) : |K b|≤1 := by
    have hbB := (Finset.mem_sdiff.mp hb).2
    dsimp [K]
    rw [houtside a ha b hbB,sub_zero,abs_mul,abs_of_nonneg (edge_nonneg G a b)]
    exact (mul_le_mul_of_nonneg_left (hs (j a) (j b)) (edge_nonneg G a b)).trans
      (by simpa using edge_le_one G a b)
  have he : softLinearRow (edge G) j u s a-softLinearRow W j u s a=
      -(∑ b,K b*(u a-u b)) := by
    unfold softLinearRow
    have hp : (∑ b,edge G a b*QuarterSupport.pairSin (j a) (j b)*(u a-u b)*(s (j a)-s (j b)))-
        (∑ b,W a b*QuarterSupport.pairSin (j a) (j b)*(u a-u b)*(s (j a)-s (j b)))=
        ∑ b,K b*(u a-u b) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro b _hb
      dsimp [K]
      ring
    linarith only [hp]
  rw [he,abs_neg]
  have hbnd : |∑ b,K b*(u a-u b)|≤
      (∑ b∈B,L*ε*(|u a|+|u b|))+(∑ b∈outside B,(|u a|+|u b|)) := by
    calc
      _≤∑ b,|K b*(u a-u b)| := Finset.abs_sum_le_sum_abs _ _
      _=(∑ b∈B,|K b*(u a-u b)|)+(∑ b∈outside B,|K b*(u a-u b)|) :=
        (sum_main_add_outside B _).symm
      _≤_ := by
        apply add_le_add
        · apply Finset.sum_le_sum
          intro b hb
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_right (hKe b hb) (abs_nonneg _)).trans
            (mul_le_mul_of_nonneg_left (abs_sub (u a) (u b)) (by positivity))
        · apply Finset.sum_le_sum
          intro b hb
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_right (hKo b hb) (abs_nonneg _)).trans
            (by simpa using abs_sub (u a) (u b))
  have hcard : (B.card : ℝ)≤n := by exact_mod_cast (show B.card≤n by simpa using Finset.card_le_univ B)
  have hsum : (∑ b∈B,|u b|)≤∑ b,|u b| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) (fun _ _ _ => abs_nonneg _)
  have hinner := add_le_add (mul_le_mul_of_nonneg_right hcard (abs_nonneg (u a))) hsum
  have hm := mul_le_mul_of_nonneg_left hinner (show 0≤L*ε by positivity)
  simp only [Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    ← Finset.mul_sum] at hbnd
  nlinarith only [hbnd,hm]

theorem soft_linear_repair_energy {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (u : Phase n) (s : Fin 4 → ℝ)
    (hs : ∀ a b,|QuarterSupport.pairSin a b*(s a-s b)|≤1)
    (W : Fin n → Fin n → ℝ) (ε L : ℝ) (hε : 0≤ε) (hL : 0≤L)
    (hW : ∀ a∈B,∀ b∈B,W a b≤edge G a b)
    (hretain : ∀ a∈B,∀ b∈B,(1-L*ε)*edge G a b≤W a b)
    (houtside : ∀ a∈B,∀ b,b∉B→W a b=0)
    (hbad : ((outside B).card : ℝ)≤3*ε*(n : ℝ))
    (henergy : variance (outside B) u≤3*ε*variance Finset.univ u) :
    variance B (fun a => softLinearRow (edge G) j u s a-softLinearRow W j u s a)≤
      (8*L^2+72)*ε^2*(n : ℝ)^2*variance Finset.univ u := by
  exact repaired_row_error_energy B u _ ε L hε hL hbad henergy
    (soft_linear_row_repair_bound G B j u s hs W ε L hε hL hW hretain houtside)

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.soft_linear_repair_energy
