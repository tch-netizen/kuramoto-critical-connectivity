import NearQuarterEnergyTrim

open scoped BigOperators

namespace KuramotoCore.Round12.TinyTrial

theorem centered_variance_identity {n : ℕ} (B : Finset (Fin n)) (u : Phase n)
    (hB : 0<B.card) :
    variance B (fun a => u a-center B u)=variance B u-(B.card : ℝ)*(center B u)^2 := by
  have he := center_mul B u hB
  have hp (a : Fin n) : (u a-center B u)^2=
      (u a)^2-2*center B u*u a+(center B u)^2 := by ring
  unfold variance
  simp_rw [hp]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul]
  rw [← he]
  ring

/-- A small trim preserving phase energy also preserves centered energy.
The global zero-mean hypothesis fixes the rotation before trimming. -/
theorem retained_centered_energy_lower {n : ℕ} (hn : 0<n) (B : Finset (Fin n))
    (u : Phase n) (ε : ℝ) (hε : 0≤ε) (hsmall : ε≤1/12)
    (hzero : (∑ a,u a)=0)
    (hbadcard : ((outside B).card : ℝ)≤3*ε*(n : ℝ))
    (hbadenergy : variance (outside B) u≤3*ε*variance Finset.univ u) :
    (1-4*ε)*variance Finset.univ u≤variance B (fun a => u a-center B u) := by
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have hcard : ((outside B).card : ℝ)+(B.card : ℝ)=(n : ℝ) := by exact_mod_cast outside_card_add B
  have heps := mul_le_mul_of_nonneg_right hsmall hnR.le
  have hBpos : (0 : ℝ)<B.card := by nlinarith only [hcard,hbadcard,heps,hnR]
  have hB : 0<B.card := by exact_mod_cast hBpos
  have hratio : 3*((outside B).card : ℝ)≤(B.card : ℝ) := by
    nlinarith only [hcard,hbadcard,heps]
  have hsum := sum_main_add_outside B u
  rw [hzero] at hsum
  have hmean := center_mul B u hB
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (outside B) u (fun _ => (1 : ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hc
  change (∑ a ∈ outside B,u a)^2≤variance (outside B) u*((outside B).card : ℝ) at hc
  have hmean_sq : ((B.card : ℝ)*center B u)^2=(∑ a ∈ outside B,u a)^2 := by
    rw [hmean]
    rw [show (∑ a ∈ B,u a)= -(∑ a ∈ outside B,u a) by linarith only [hsum],neg_sq]
  rw [← hmean_sq] at hc
  have hV0 : 0≤variance Finset.univ u := Finset.sum_nonneg (fun a _ => sq_nonneg (u a))
  have hbadmul := mul_le_mul_of_nonneg_right hbadenergy (Nat.cast_nonneg (outside B).card)
  have hratiomul := mul_le_mul_of_nonneg_right hratio (mul_nonneg hε hV0)
  have hscaled : (B.card : ℝ)*((B.card : ℝ)*(center B u)^2)≤
      (B.card : ℝ)*(ε*variance Finset.univ u) := by
    nlinarith only [hc,hbadmul,hratiomul]
  have hloss := (mul_le_mul_left hBpos).mp hscaled
  have hs := variance_split B u
  rw [centered_variance_identity B u hB]
  nlinarith only [hloss,hs,hbadenergy]

theorem localMinimum_goodSet_centered_energy {n : ℕ} (hn : 0<n) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (ε : ℝ) (hε : 0<ε) (hsmall : ε≤1/50) (hu : ∀ a,|u a|≤ε)
    (hzero : (∑ a,u a)=0) :
    let B := oppositeGoodSet G j ε
    (1-4*ε)*variance Finset.univ u≤variance B (fun a => u a-center B u) := by
  apply retained_centered_energy_lower hn (oppositeGoodSet G j ε) u ε hε.le
    (by linarith only [hsmall]) hzero
  · exact localMinimum_goodSet_card hn G h α j m u hθ ε hε hsmall hu
  · exact (localMinimum_goodSet_energy hn G h α j m u hθ ε hε.le hsmall hu).1

end KuramotoCore.Round12.TinyTrial

#print axioms KuramotoCore.Round12.TinyTrial.localMinimum_goodSet_centered_energy
