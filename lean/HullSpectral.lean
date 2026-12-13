import HullDefs

noncomputable section
namespace KuramotoCore.Round12.Hull
open Quartic PhysicalDual Real

theorem gram_form {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (h : A.PosSemidef) :
    ∃ F : Matrix (Fin m) (Fin m) ℝ, ∀v w : Fin m → ℝ,
      dotProduct (v-w) (A.mulVec (v-w)) =
        ∑k,(F.mulVec v k-F.mulVec w k)^2 := by
  obtain ⟨F,rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp h
  refine ⟨F,fun v w=>?_⟩
  rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_conjTranspose]
  simp only [star_trivial,Matrix.mulVec_sub,dotProduct,Pi.sub_apply,pow_two]

variable {n : ℕ}

theorem physical_lower (G : Graph n) {θ : Phase n} (h : IsLocalMinimum G θ)
    {μ : ℝ} (hd : μ*(n:ℝ)≤(minimumDegree G:ℝ)+1) (D : Data) (hD : D.Valid) :
    2*μ*av (fun i=>sin (2*θ i)^2*D.A (θ i)) ≤
      av (fun i=>av (fun j=>D.P (θ i) (θ j))) := by
  classical
  have hm (i : Fin n) : μ*(n:ℝ)≤(G.degree i:ℝ)+1 := by
    have hh : minimumDegree G≤G.degree i := G.minDegree_le_degree i
    exact hd.trans (add_le_add_right (by exact_mod_cast hh : (minimumDegree G:ℝ)≤(G.degree i:ℝ)) 1)
  obtain ⟨F,hF⟩ := gram_form hD.f_psd
  let V := fun k : Fin 10 => fun i => F.mulVec (c5 (θ i)) k
  let a := fun i => sin (2*θ i)^2*D.A (θ i)
  let b := fun i => D.B (θ i)
  have hk (i j : Fin n) : kernel θ a b V i j ≤ D.P (θ i) (θ j) := by
    apply le_trans _ (hD.K_le _ _)
    unfold kernel Data.K a b V
    rw [hF,← Finset.mul_sum,mul_comm (sin (θ i-θ j))]
  have hh := localMinimum_dual_envelope G h a b V (μ*(n:ℝ))
    (fun i=>mul_nonneg (sq_nonneg _) (hD.A_nonneg _)) hm
    (fun i j=>D.P (θ i) (θ j)) (fun i j=>hD.P_nonneg _ _) hk
  change 2*μ*av a ≤ _
  simp only [av,← Finset.sum_div]
  convert div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hh (Nat.cast_nonneg n))
    (Nat.cast_nonneg n) using 1
  by_cases hn : n=0
  · simp [hn]
  · have hn' : (n:ℝ)≠0 := by exact_mod_cast hn
    field_simp
    ring

end KuramotoCore.Round12.Hull
end

#print axioms KuramotoCore.Round12.Hull.physical_lower
