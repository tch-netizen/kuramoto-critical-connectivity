import HullMatrices

noncomputable section
namespace KuramotoCore.Round12.Hull

theorem castEntries_psd {m : ℕ} (A : Fin m → Fin m → ℤ) (d : ℤ)
    (t : Fin m → ℤ) (W : Fin m → Fin m → ℤ)
    (hd : 0<d) (ht : ∀k,0≤t k)
    (hW : ∀i j,d*A i j=∑k,t k*W k i*W k j) :
    (castEntries A).PosSemidef := by
  have hp : (0:ℝ)<d := by exact_mod_cast hd
  let F : Matrix (Fin m) (Fin m) ℝ :=
    fun k i=>Real.sqrt ((t k:ℝ)/d)*W k i
  apply Matrix.posSemidef_iff_eq_transpose_mul_self.mpr
  refine ⟨F,?_⟩
  ext i j
  have he := congrArg (fun z : ℤ => (z:ℝ)) (hW i j)
  simp only [Int.cast_mul,Int.cast_sum] at he
  apply (mul_right_inj' hp.ne').mp
  change (d:ℝ)*A i j=_
  rw [he,Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have ht' : (0:ℝ)≤t k := by exact_mod_cast ht k
  have hs := Real.sq_sqrt (div_nonneg ht' hp.le)
  simp only [F,Matrix.conjTranspose_apply,star_trivial]
  linear_combination -((d:ℝ)*(W k i:ℝ)*(W k j:ℝ))*hs -
    (W k i:ℝ)*(W k j:ℝ)*(div_mul_cancel₀ (t k:ℝ) hp.ne')

end KuramotoCore.Round12.Hull
end

#print axioms KuramotoCore.Round12.Hull.castEntries_psd
