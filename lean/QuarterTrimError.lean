import QuarterRepairError

open scoped BigOperators

namespace KuramotoCore.QuarterRepair

open Round12.TinyTrial

theorem abs_double_sum_le_card {n : ℕ} (A B : Finset (Fin n))
    (f : Fin n → Fin n → ℝ) (T : ℝ) (hf : ∀ a b,|f a b|≤T) :
    |∑ a ∈ A,∑ b ∈ B,f a b|≤T*(A.card : ℝ)*(B.card : ℝ) := by
  calc
    _ ≤ ∑ a ∈ A,|∑ b ∈ B,f a b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ A,∑ b ∈ B,|f a b| :=
      Finset.sum_le_sum (fun a _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _a ∈ A,∑ _b ∈ B,T :=
      Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => hf a b))
    _ = _ := by simp; ring

theorem full_minus_retained_pair_sum {n : ℕ} (B : Finset (Fin n))
    (f : Fin n → Fin n → ℝ) :
    (∑ a,∑ b,f a b)-(∑ a ∈ B,∑ b ∈ B,f a b)=
      (∑ a ∈ B,∑ b ∈ outside B,f a b)+(∑ a ∈ outside B,∑ b,f a b) := by
  have hs := sum_main_add_outside B (fun a => ∑ b,f a b)
  have hr (a : Fin n) := sum_main_add_outside B (f a)
  have hb : (∑ a ∈ B,∑ b,f a b)=
      (∑ a ∈ B,∑ b ∈ B,f a b)+(∑ a ∈ B,∑ b ∈ outside B,f a b) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a _ => (hr a).symm)
  linarith only [hs,hb]

theorem restricted_pair_error {n : ℕ} (B : Finset (Fin n))
    (f : Fin n → Fin n → ℝ) (T : ℝ) (hT : 0≤T) (hf : ∀ a b,|f a b|≤T) :
    |(∑ a,∑ b,f a b)-(∑ a ∈ B,∑ b ∈ B,f a b)|≤
      2*T*(n : ℝ)*((outside B).card : ℝ) := by
  rw [full_minus_retained_pair_sum]
  have h1 := abs_double_sum_le_card B (outside B) f T hf
  have h2 := abs_double_sum_le_card (outside B) Finset.univ f T hf
  simp only [Finset.card_univ,Fintype.card_fin] at h2
  have hcard : (B.card : ℝ)≤n := by
    exact_mod_cast (show B.card≤n by simpa using Finset.card_le_univ B)
  have hm := mul_le_mul_of_nonneg_left hcard
    (mul_nonneg hT (Nat.cast_nonneg (outside B).card))
  have ha := abs_add (∑ a ∈ B,∑ b ∈ outside B,f a b) (∑ a ∈ outside B,∑ b,f a b)
  nlinarith only [h1,h2,hm,ha]

theorem variance_le_radius_abs_sum {n : ℕ} (u : Phase n) (ε : ℝ)
    (hu : ∀ a,|u a|≤ε) : variance Finset.univ u≤ε*(∑ a,|u a|) := by
  unfold variance
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _ha
  have hh := mul_le_mul_of_nonneg_right (hu a) (abs_nonneg (u a))
  simpa only [← pow_two,sq_abs] using hh

/-- The all-vertex quotient can be compared with retained blocks at a cost
controlled by the actual phase-square norm. -/
theorem physical_trim_sine_error {n : ℕ} (hn : 0<n) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (ε : ℝ) (hε : 0≤ε) (hsmall : ε≤1/50) (hu : ∀ a,|u a|≤ε)
    (f : Fin n → Fin n → ℝ) (hf : ∀ a b,|f a b|≤2*ε) :
    let B := oppositeGoodSet G j ε
    |(∑ a,∑ b,f a b)-(∑ a ∈ B,∑ b ∈ B,f a b)|≤
      12*ε*(n : ℝ)*(∑ a,|u a|) := by
  let B := oppositeGoodSet G j ε
  have he := restricted_pair_error B f (2*ε) (by positivity) hf
  have hb := localMinimum_goodSet_card_energy hn G h α j m u hθ ε (fun a => (hu a).trans hsmall)
  have hm := mul_le_mul_of_nonneg_left hb (show 0≤4*(n : ℝ) by positivity)
  have hv := variance_le_radius_abs_sum u ε hu
  have hvm := mul_le_mul_of_nonneg_left hv (show 0≤12*(n : ℝ) by positivity)
  nlinarith only [he,hm,hvm]

theorem finite_bipartite_mean_difference {A B : Type} [Fintype A] [Fintype B]
    (W : A → B → ℝ) (u : A → ℝ) (v : B → ℝ) :
    (∑ a,∑ b,W a b*(u a-v b))=
      (∑ a,u a*(∑ b,W a b))-(∑ b,v b*(∑ a,W a b)) := by
  simp only [mul_sub,Finset.sum_sub_distrib]
  congr 1
  · simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _ha
    apply Finset.sum_congr rfl
    intro b _hb
    ring
  · rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _hb
    apply Finset.sum_congr rfl
    intro a _ha
    ring

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.physical_trim_sine_error
