import NearQuarterOpposite
import StrayTorque

open scoped BigOperators

namespace KuramotoCore.Round12.TinyTrial

theorem pair_sin_frozen_error {n : ℕ} (θ : Phase n) (α : ℝ)
    (j : Fin n → Fin 4) (m : Fin n → ℤ) (t : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+t a+(2*Real.pi)*(m a : ℝ))
    (a b : Fin n) :
    |Real.sin (θ a-θ b)-QuarterSupport.pairSin (j a) (j b)|≤|t a|+|t b| := by
  let A := QuarterSupport.angle (j a)-QuarterSupport.angle (j b)
  have hs : Real.sin A=QuarterSupport.pairSin (j a) (j b) := by
    simp only [A,Real.sin_sub,(QuarterSupport.angle_trig _).1,
      (QuarterSupport.angle_trig _).2,QuarterSupport.pairSin]
  have he : θ a-θ b=A+(t a-t b)+((m a-m b : ℤ) : ℝ)*(2*Real.pi) := by
    dsimp [A]
    rw [hθ a,hθ b]
    push_cast
    ring
  rw [he,Real.sin_add_int_mul_two_pi,← hs]
  calc
    _ ≤ |A+(t a-t b)-A| := sin_difference_le _ _
    _ = |t a-t b| := by congr 1; ring
    _ ≤ |t a|+|t b| := abs_sub (t a) (t b)

theorem pairSin_row_identity (W : Fin 4 → ℝ) (l : Fin 4) :
    (∑ k,W k*QuarterSupport.pairSin l k)=W (l+3)-W (l+1) := by
  fin_cases l <;>
    norm_num [Fin.sum_univ_succ,QuarterSupport.pairSin,
      QuarterSupport.quarterSin,QuarterSupport.quarterCos]
  · change W 3-W 1=W 3-W 1
    rfl
  · change W 0-W 2=W 0-W 2
    rfl
  · change W 1-W 3=W 1-W 3
    rfl
  · change W 2-W 0=W 2-W 0
    rfl

/-- The frozen-quarter row torque is controlled directly from actual physical
stationarity. The exceptional set is charged only by its cardinality. -/
theorem localMinimum_frozen_torque_bound {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (α : ℝ) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (m : Fin n → ℤ) (t : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+t a+(2*Real.pi)*(m a : ℝ))
    (e : Fin n) :
    |mainWeight G B j e (j e+1)-mainWeight G B j e (j e+3)|≤
      (B.card : ℝ)*|t e|+(∑ a ∈ B,|t a|)+((outside B).card : ℝ) := by
  classical
  let S := ∑ a ∈ B,edge G e a*Real.sin (θ e-θ a)
  let F := ∑ a ∈ outside B,edge G e a*Real.sin (θ e-θ a)
  let D := ∑ a ∈ B,edge G e a*(QuarterSupport.pairSin (j e) (j a)-Real.sin (θ e-θ a))
  have hforce : (∑ a,edge G e a*Real.sin (θ e-θ a))=0 := by
    have hh := (localMinimum_vertex_conditions G h e).1
    simpa only [edge,ite_mul,one_mul,zero_mul] using hh
  have hSF : S+F=0 := by
    have hh := sum_main_add_outside B (fun a => edge G e a*Real.sin (θ e-θ a))
    rw [hforce] at hh
    exact hh
  have hF : |F|≤((outside B).card : ℝ) := by
    calc
      _ ≤ ∑ a ∈ outside B,|edge G e a*Real.sin (θ e-θ a)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ outside B,(1 : ℝ) := by
        apply Finset.sum_le_sum
        intro a ha
        by_cases had : G.Adj e a
        · simpa [edge,had] using Real.abs_sin_le_one (θ e-θ a)
        · simp [edge,had]
      _ = _ := by simp
  have hD : |D|≤(B.card : ℝ)*|t e|+∑ a ∈ B,|t a| := by
    calc
      _ ≤ ∑ a ∈ B,|edge G e a*(QuarterSupport.pairSin (j e) (j a)-Real.sin (θ e-θ a))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ B,(|t e|+|t a|) := by
        apply Finset.sum_le_sum
        intro a ha
        by_cases had : G.Adj e a
        · simpa only [edge,had,if_true,one_mul,abs_sub_comm] using
            pair_sin_frozen_error θ α j m t hθ e a
        · simp only [edge,had,if_false,zero_mul,abs_zero]
          exact add_nonneg (abs_nonneg _) (abs_nonneg _)
      _ = _ := by simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  have hid : mainWeight G B j e (j e+3)-mainWeight G B j e (j e+1)=S+D := by
    rw [← pairSin_row_identity (mainWeight G B j e) (j e),sum_mainWeight_mul]
    dsimp [S,D]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  rw [abs_sub_comm,hid,show S = -F by linarith only [hSF]]
  have hh := abs_add (-F) D
  rw [abs_neg] at hh
  linarith only [hh,hF,hD]

theorem localMinimum_uniform_frozen_torque_bound {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (α : ℝ) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (m : Fin n → ℤ) (t : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+t a+(2*Real.pi)*(m a : ℝ))
    (ε : ℝ) (ht : ∀ a,|t a|≤ε) (e : Fin n) :
    |mainWeight G B j e (j e+1)-mainWeight G B j e (j e+3)|≤
      2*ε*(B.card : ℝ)+((outside B).card : ℝ) := by
  have hb := localMinimum_frozen_torque_bound G h α B j m t hθ e
  have hs : (∑ a ∈ B,|t a|)≤(B.card : ℝ)*ε := by
    calc
      _ ≤ ∑ _a ∈ B,ε := Finset.sum_le_sum (fun a _ => ht a)
      _ = _ := by simp
  have he := mul_le_mul_of_nonneg_left (ht e) (Nat.cast_nonneg B.card)
  nlinarith only [hb,hs,he]

end KuramotoCore.Round12.TinyTrial

#print axioms KuramotoCore.Round12.TinyTrial.localMinimum_frozen_torque_bound
#print axioms KuramotoCore.Round12.TinyTrial.localMinimum_uniform_frozen_torque_bound
