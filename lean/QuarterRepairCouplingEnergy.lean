import QuarterPhysicalCoupling

open scoped BigOperators

namespace KuramotoCore.QuarterRepair

open Round12.TinyTrial QuarterKernel

theorem full_absolute_offset_energy {n : ℕ} (u : Phase n) :
    (∑ a,((n : ℝ)*|u a|+∑ b,|u b|)^2)≤4*(n : ℝ)^2*variance Finset.univ u := by
  let U := ∑ a,|u a|
  have hp (a : Fin n) : ((n : ℝ)*|u a|+U)^2≤2*(n : ℝ)^2*(u a)^2+2*U^2 := by
    have hh := sq_nonneg ((n : ℝ)*|u a|-U)
    have he : |u a|^2=(u a)^2 := sq_abs _
    nlinarith only [hh,he]
  have hh := Finset.sum_le_sum (fun a (_ : a∈(Finset.univ : Finset (Fin n))) => hp a)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  have hU : U^2≤(n : ℝ)*variance Finset.univ u := abs_sum_sq_le_variance Finset.univ u
  have hm := mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg n : (0 : ℝ)≤n)
  change _≤2*(n : ℝ)^2*variance Finset.univ u+2*((n : ℝ)*U^2) at hh
  nlinarith only [hh,hm]

theorem trimmed_absolute_offset_energy {n : ℕ} (B : Finset (Fin n)) (u : Phase n)
    (ε : ℝ) (hε : 0≤ε)
    (hbad : ((outside B).card : ℝ)≤3*ε*(n : ℝ))
    (henergy : variance (outside B) u≤3*ε*variance Finset.univ u) :
    (∑ a∈B,(((outside B).card : ℝ)*|u a|+∑ b∈outside B,|u b|)^2)≤
      36*ε^2*(n : ℝ)^2*variance Finset.univ u := by
  let b : ℝ := (outside B).card
  let U := ∑ a∈outside B,|u a|
  have hn : (0 : ℝ)≤n := Nat.cast_nonneg n
  have hb : 0≤b := Nat.cast_nonneg _
  have hV : 0≤variance Finset.univ u := Finset.sum_nonneg (fun a _ => sq_nonneg _)
  have hU := Finset.sum_mul_sq_le_sq_mul_sq (outside B) (fun a => |u a|) (fun _ => (1 : ℝ))
  simp only [mul_one,sq_abs,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hU
  change U^2≤variance (outside B) u*b at hU
  have hm := mul_le_mul henergy hbad hb (show 0≤3*ε*variance Finset.univ u by positivity)
  have hUsq : U^2≤9*ε^2*(n : ℝ)*variance Finset.univ u := by nlinarith only [hU,hm]
  have hbsq : b^2≤9*ε^2*(n : ℝ)^2 := by
    have hh := pow_le_pow_left₀ hb hbad 2
    nlinarith only [hh]
  have hp (a : Fin n) : (b*|u a|+U)^2≤2*b^2*(u a)^2+2*U^2 := by
    have hh := sq_nonneg (b*|u a|-U)
    have he : |u a|^2=(u a)^2 := sq_abs _
    nlinarith only [hh,he]
  have hsub : (∑ a∈B,(b*|u a|+U)^2)≤∑ a,(b*|u a|+U)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) (fun a _ _ => sq_nonneg _)
  have hs := Finset.sum_le_sum (fun a (_ : a∈(Finset.univ : Finset (Fin n))) => hp a)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  change _≤2*b^2*variance Finset.univ u+2*((n : ℝ)*U^2) at hs
  have hbv := mul_le_mul_of_nonneg_right hbsq hV
  have hun := mul_le_mul_of_nonneg_left hUsq hn
  nlinarith only [hsub,hs,hbv,hun]

theorem repaired_row_error_energy {n : ℕ} (B : Finset (Fin n)) (u R : Phase n)
    (ε L : ℝ) (hε : 0≤ε) (hL : 0≤L)
    (hbad : ((outside B).card : ℝ)≤3*ε*(n : ℝ))
    (henergy : variance (outside B) u≤3*ε*variance Finset.univ u)
    (hR : ∀ a∈B,|R a|≤L*ε*((n : ℝ)*|u a|+∑ b,|u b|)+
      ((outside B).card : ℝ)*|u a|+∑ b∈outside B,|u b|) :
    variance B R≤(8*L^2+72)*ε^2*(n : ℝ)^2*variance Finset.univ u := by
  let A := fun a => (n : ℝ)*|u a|+∑ b,|u b|
  let T := fun a => ((outside B).card : ℝ)*|u a|+∑ b∈outside B,|u b|
  have hA (a : Fin n) : 0≤A a := by
    dsimp [A]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg n) (abs_nonneg _)) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  have hT (a : Fin n) : 0≤T a := by
    dsimp [T]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  have hp (a : Fin n) (ha : a∈B) : (R a)^2≤2*L^2*ε^2*(A a)^2+2*(T a)^2 := by
    have hAa := hA a
    have hTa := hT a
    have hb : |R a|≤L*ε*A a+T a := by simpa only [A,T,add_assoc] using hR a ha
    have hh := (sq_le_sq₀ (abs_nonneg (R a)) (show 0≤L*ε*A a+T a by positivity)).mpr hb
    rw [sq_abs] at hh
    nlinarith only [hh,sq_nonneg (L*ε*A a-T a)]
  have hs := Finset.sum_le_sum (fun a ha => hp a ha)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hs
  have hAs : (∑ a∈B,(A a)^2)≤4*(n : ℝ)^2*variance Finset.univ u :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
      (fun a _ _ => sq_nonneg (A a))).trans (full_absolute_offset_energy u)
  have hTs := trimmed_absolute_offset_energy B u ε hε hbad henergy
  have hAm := mul_le_mul_of_nonneg_left hAs (show 0≤L^2*ε^2 by positivity)
  change variance B R≤_ at hs
  nlinarith only [hs,hAm,hTs]

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.repaired_row_error_energy
