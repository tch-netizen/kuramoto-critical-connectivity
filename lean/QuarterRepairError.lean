import QuarterPhysicalQuotient
import NearQuarterEnergyTrim

open scoped BigOperators

namespace KuramotoCore.QuarterRepair

theorem sine_linear_error_small (d ε : ℝ) (_hε : 0≤ε) (hεsmall : ε≤1/2)
    (hd : |d|≤2*ε) : |Real.sin d-d|≤2*ε*|d| := by
  have hs := Round12.abs_sin_sub_identity_le_cube d
  have h0 := abs_nonneg d
  have h1 : |d|≤1 := by linarith only [hd,hεsmall]
  have hcube := mul_nonneg (sq_nonneg (|d|)) (sub_nonneg.mpr h1)
  have hsq := mul_le_mul_of_nonneg_right hd h0
  nlinarith only [hs,hcube,hsq,sq_nonneg (|d|)]

/-- Relative deletion produces a finite first-order error bound at each
edge. The proof uses an actual remainder inequality, not a formal series. -/
theorem repaired_sine_edge_error (W V x y ε L : ℝ)
    (hW0 : 0≤W) (hW1 : W≤1) (hV : V≤W)
    (hretain : (1-L*ε)*W≤V)
    (hε : 0≤ε) (hεsmall : ε≤1/2) (hL : 0≤L)
    (hx : |x|≤ε) (hy : |y|≤ε) :
    |W*Real.sin (x-y)-V*(x-y)|≤(L+2)*ε*(|x|+|y|) := by
  have hd : |x-y|≤2*ε := (abs_sub x y).trans (by linarith only [hx,hy])
  have hs := sine_linear_error_small (x-y) ε hε hεsmall hd
  have hdel : 0≤W-V := sub_nonneg.mpr hV
  have hdelup : W-V≤L*ε*W := by nlinarith only [hretain]
  have he : W*Real.sin (x-y)-V*(x-y)=
      W*(Real.sin (x-y)-(x-y))+(W-V)*(x-y) := by ring
  rw [he]
  calc
    _ ≤ |W*(Real.sin (x-y)-(x-y))|+|(W-V)*(x-y)| := abs_add _ _
    _ = W*|Real.sin (x-y)-(x-y)|+(W-V)*|x-y| := by
      rw [abs_mul,abs_mul,abs_of_nonneg hW0,abs_of_nonneg hdel]
    _ ≤ W*(2*ε*|x-y|)+(L*ε*W)*|x-y| := by
      exact add_le_add (mul_le_mul_of_nonneg_left hs hW0)
        (mul_le_mul_of_nonneg_right hdelup (abs_nonneg _))
    _ = (L+2)*ε*W*|x-y| := by ring
    _ ≤ (L+2)*ε*|x-y| := by
      have hh := mul_le_mul_of_nonneg_left hW1 (show 0≤(L+2)*ε by positivity)
      simpa only [mul_one] using mul_le_mul_of_nonneg_right hh (abs_nonneg (x-y))
    _ ≤ _ := mul_le_mul_of_nonneg_left (abs_sub x y) (by positivity)

theorem repaired_sine_block_error {A B : Type} [Fintype A] [Fintype B]
    (W V : A → B → ℝ) (u : A → ℝ) (v : B → ℝ) (ε L : ℝ)
    (hW0 : ∀ a b,0≤W a b) (hW1 : ∀ a b,W a b≤1)
    (hV : ∀ a b,V a b≤W a b) (hretain : ∀ a b,(1-L*ε)*W a b≤V a b)
    (hε : 0≤ε) (hεsmall : ε≤1/2) (hL : 0≤L)
    (hu : ∀ a,|u a|≤ε) (hv : ∀ b,|v b|≤ε) :
    |(∑ a,∑ b,W a b*Real.sin (u a-v b))-(∑ a,∑ b,V a b*(u a-v b))|≤
      (L+2)*ε*((Fintype.card B : ℝ)*(∑ a,|u a|)+(Fintype.card A : ℝ)*(∑ b,|v b|)) := by
  rw [← Finset.sum_sub_distrib]
  have he (a : A) : (∑ b,W a b*Real.sin (u a-v b))-(∑ b,V a b*(u a-v b))=
      ∑ b,(W a b*Real.sin (u a-v b)-V a b*(u a-v b)) := (Finset.sum_sub_distrib).symm
  simp_rw [he]
  calc
    _ ≤ ∑ a,|∑ b,(W a b*Real.sin (u a-v b)-V a b*(u a-v b))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a,∑ b,|W a b*Real.sin (u a-v b)-V a b*(u a-v b)| :=
      Finset.sum_le_sum (fun a _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ a,∑ b,(L+2)*ε*(|u a|+|v b|) := by
      apply Finset.sum_le_sum
      intro a _ha
      exact Finset.sum_le_sum (fun b _ => repaired_sine_edge_error
        (W a b) (V a b) (u a) (v b) ε L (hW0 a b) (hW1 a b) (hV a b)
        (hretain a b) hε hεsmall hL (hu a) (hv b))
    _ = _ := by
      simp only [Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.repaired_sine_block_error
