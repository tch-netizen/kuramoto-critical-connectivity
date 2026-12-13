import RationalGraphDefs

open scoped BigOperators

namespace KuramotoCore.RationalEncoding

/-- One finite family of nonnegative rationals has a positive natural denominator. -/
theorem exists_common_denominator {I : Type*} [Fintype I] (q : I → ℚ)
    (hq : ∀ i, 0≤q i) :
    ∃ D : ℕ, 0 < D ∧ ∃ a : I → ℕ, ∀ i, (a i : ℝ)=(D : ℝ)*(q i : ℝ) := by
  classical
  let D : ℕ := ∏ i, (q i).den
  have hD : 0 < D := Finset.prod_pos (fun i _ => (q i).den_pos)
  have hdiv (i : I) : (q i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  let a : I → ℕ := fun i => (q i).num.natAbs * (D/(q i).den)
  refine ⟨D,hD,a,?_⟩
  intro i
  have hm : (q i).den*(D/(q i).den)=D := Nat.mul_div_cancel' (hdiv i)
  have hnumZ : ((q i).num.natAbs : ℤ)=(q i).num :=
    Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (hq i))
  have hnum : ((q i).num.natAbs : ℚ)=((q i).num : ℚ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) hnumZ
  have hid : (a i : ℚ)=(D : ℚ)*q i := by
    dsimp [a]
    rw [Nat.cast_mul,hnum]
    have hmr : ((q i).den : ℚ)*(D/(q i).den : ℕ)=D := by exact_mod_cast hm
    have hden : ((q i).den : ℚ)≠0 := by exact_mod_cast (q i).den_ne_zero
    calc
      _ = ((q i).num : ℚ)/((q i).den : ℚ)*
          (((q i).den : ℚ)*(D/(q i).den : ℕ)) := by field_simp; ring
      _ = _ := by rw [(q i).num_div_den,hmr,mul_comm]
  exact_mod_cast hid

theorem exists_positive_mass_encoding {n : ℕ} (x : Fin n → ℚ)
    (hx : ∀ i, 0 < x i) (hsum : ∑ i, x i=1) :
    ∃ M : ℕ, 0 < M ∧ ∃ a : Fin n → ℕ,
      (∀ i, 0 < a i) ∧ (∑ i, a i)=M ∧
      (∀ i, (a i : ℝ)=(M : ℝ)*(x i : ℝ)) := by
  obtain ⟨M,hM,a,ha⟩ := exists_common_denominator x (fun i => (hx i).le)
  refine ⟨M,hM,a,?_,?_,ha⟩
  · intro i
    have ht : (0 : ℝ) < a i := by
      rw [ha i]
      exact mul_pos (by exact_mod_cast hM) (by exact_mod_cast hx i)
    exact_mod_cast ht
  · have hs : (∑ i, (a i : ℝ))=(M : ℝ) := by
      simp_rw [ha]
      rw [← Finset.mul_sum]
      have hsr : (∑ i, (x i : ℝ))=1 := by exact_mod_cast hsum
      rw [hsr,mul_one]
    exact_mod_cast hs

theorem exists_density_encoding {n : ℕ} (ρ : Fin n → Fin n → ℚ)
    (hρ0 : ∀ i j, 0≤ρ i j) (hρ1 : ∀ i j, ρ i j≤1)
    (hsym : ∀ i j, ρ i j=ρ j i) (hdiag : ∀ i, ρ i i=0) :
    ∃ D : ℕ, 0 < D ∧ ∃ K : Fin n → Fin n → ℕ,
      (∀ i j, K i j=K j i) ∧ (∀ i, K i i=0) ∧ (∀ i j, K i j≤D) ∧
      (∀ i j, (ρ i j : ℝ)=(K i j : ℝ)/(D : ℝ)) := by
  obtain ⟨D,hD,a,ha⟩ := exists_common_denominator
    (fun ij : Fin n × Fin n => ρ ij.1 ij.2) (fun ij => hρ0 ij.1 ij.2)
  let K := fun i j => a (i,j)
  have he (i j : Fin n) : (K i j : ℝ)=(D : ℝ)*(ρ i j : ℝ) := ha (i,j)
  have hDr : (0 : ℝ)<D := by exact_mod_cast hD
  refine ⟨D,hD,K,?_,?_,?_,?_⟩
  · intro i j
    have h : (K i j : ℝ)=(K j i : ℝ) := by rw [he,he,hsym]
    exact_mod_cast h
  · intro i
    have h : (K i i : ℝ)=0 := by rw [he,hdiag]; simp
    exact_mod_cast h
  · intro i j
    have h : (K i j : ℝ)≤D := by
      rw [he]
      have h1 : (ρ i j : ℝ)≤1 := by exact_mod_cast hρ1 i j
      nlinarith only [mul_le_mul_of_nonneg_left h1 hDr.le]
    exact_mod_cast h
  · intro i j
    apply (eq_div_iff hDr.ne').mpr
    rw [he]
    ring

end KuramotoCore.RationalEncoding

#print axioms KuramotoCore.RationalEncoding.exists_common_denominator
#print axioms KuramotoCore.RationalEncoding.exists_positive_mass_encoding
#print axioms KuramotoCore.RationalEncoding.exists_density_encoding
