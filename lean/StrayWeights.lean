import TinyTrialDefs
import QuarterMassBounds
import StrayIdealRow

open scoped BigOperators

namespace KuramotoCore.Round12.TinyTrial

noncomputable def mainWeight {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (e : Fin n) (l : Fin 4) : ℝ := by
  classical
  exact ∑ a ∈ B, if j a=l then edge G e a else 0

theorem sum_mainWeight_mul {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (e : Fin n) (f : Fin 4 → ℝ) :
    (∑ l, mainWeight G B j e l*f l) = ∑ a ∈ B, edge G e a*f (j a) := by
  classical
  unfold mainWeight
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [ite_mul,zero_mul]
  simp

theorem sum_mainWeight {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (e : Fin n) :
    (∑ l, mainWeight G B j e l) = ∑ a ∈ B, edge G e a := by
  simpa only [mul_one] using sum_mainWeight_mul G B j e (fun _ => 1)

theorem mainWeight_nonneg {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (e : Fin n) (l : Fin 4) :
    0 ≤ mainWeight G B j e l := by
  classical
  unfold mainWeight
  apply Finset.sum_nonneg
  intro a ha
  split_ifs
  · exact edge_nonneg _ _ _
  · exact le_rfl

theorem mainWeight_le_group_card {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (e : Fin n) (l : Fin 4) :
    mainWeight G B j e l ≤ ((group B j l).card : ℝ) := by
  classical
  unfold mainWeight group
  calc
    _ ≤ ∑ a ∈ B, if j a=l then (1 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro a ha
      split_ifs
      · exact edge_le_one _ _ _
      · exact le_rfl
    _ = _ := by simp [Finset.sum_ite]

theorem sum_main_add_outside {n : ℕ} (B : Finset (Fin n)) (f : Fin n → ℝ) :
    (∑ a ∈ B, f a)+(∑ a ∈ outside B, f a) = ∑ a, f a := by
  classical
  unfold outside
  exact Finset.sum_add_sum_compl B f

theorem sum_edge_eq_degree {n : ℕ} (G : Graph n) [DecidableRel G.Adj] (e : Fin n) :
    (∑ a, edge G e a) = (G.degree e : ℝ) := by
  classical
  simp only [edge,SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
  convert Finset.sum_boole (G.Adj e) (Finset.univ : Finset (Fin n)) using 1
  apply Finset.sum_congr rfl
  intro a ha
  by_cases had : G.Adj e a <;> simp [had]

theorem mainWeight_total_ge_degree_sub_outside {n : ℕ} (G : Graph n)
    [DecidableRel G.Adj] (B : Finset (Fin n)) (j : Fin n → Fin 4) (e : Fin n) :
    (G.degree e : ℝ)-((outside B).card : ℝ) ≤ ∑ l, mainWeight G B j e l := by
  classical
  rw [sum_mainWeight]
  have he := sum_main_add_outside B (fun a => edge G e a)
  rw [sum_edge_eq_degree] at he
  have hb : (∑ a ∈ outside B, edge G e a) ≤ ((outside B).card : ℝ) := by
    calc
      _ ≤ ∑ a ∈ outside B, (1 : ℝ) := Finset.sum_le_sum (fun a _ => edge_le_one _ _ _)
      _ = _ := by simp
  linarith only [he,hb]

theorem cornerRe_eq_quarterCos (j : Fin 4) :
    QuarterTrial.cornerRe j=QuarterSupport.quarterCos j := by
  fin_cases j <;> norm_num [QuarterTrial.cornerRe,QuarterSupport.quarterCos]

theorem cornerIm_eq_quarterSin (j : Fin 4) :
    QuarterTrial.cornerIm j=QuarterSupport.quarterSin j := by
  fin_cases j <;> norm_num [QuarterTrial.cornerIm,QuarterSupport.quarterSin]

theorem phase_sin_main {n : ℕ} (θ : Phase n) (α : ℝ) (j : Fin n → Fin 4)
    (m : Fin n → ℤ) (t : Phase n)
    (hθ : ∀ a, θ a=α+QuarterSupport.angle (j a)+t a+(2*Real.pi)*(m a : ℝ))
    (e a : Fin n) :
    Real.sin (θ e-θ a)=Real.sin (θ e-α-QuarterSupport.angle (j a)-t a) := by
  have he : θ e-θ a = θ e-α-QuarterSupport.angle (j a)-t a+
      ((-m a : ℤ) : ℝ)*(2*Real.pi) := by rw [hθ a]; push_cast; ring
  rw [he,Real.sin_add_int_mul_two_pi]

theorem phase_cos_main {n : ℕ} (θ : Phase n) (α : ℝ) (j : Fin n → Fin 4)
    (m : Fin n → ℤ) (t : Phase n)
    (hθ : ∀ a, θ a=α+QuarterSupport.angle (j a)+t a+(2*Real.pi)*(m a : ℝ))
    (e a : Fin n) :
    Real.cos (θ e-θ a)=Real.cos (θ e-α-QuarterSupport.angle (j a)-t a) := by
  have he : θ e-θ a = θ e-α-QuarterSupport.angle (j a)-t a+
      ((-m a : ℤ) : ℝ)*(2*Real.pi) := by rw [hθ a]; push_cast; ring
  rw [he,Real.cos_add_int_mul_two_pi]

theorem sin_difference_le (x y : ℝ) : |Real.sin x-Real.sin y| ≤ |x-y| := by
  have hh := QuarterOffsets.cos_difference_le (Real.pi/2-x) (Real.pi/2-y)
  simpa only [Real.cos_pi_div_two_sub,
    show Real.pi/2-x-(Real.pi/2-y)=-(x-y) by ring,abs_neg] using hh

end KuramotoCore.Round12.TinyTrial

#print axioms KuramotoCore.Round12.TinyTrial.mainWeight_total_ge_degree_sub_outside
#print axioms KuramotoCore.Round12.TinyTrial.phase_sin_main
#print axioms KuramotoCore.Round12.TinyTrial.phase_cos_main
