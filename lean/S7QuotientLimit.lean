import S7LeadingForm
import S7FullContinuity
import FiniteFormPerturb

open scoped BigOperators
open Filter Topology

namespace KuramotoCore.S7Analytic

noncomputable def quotient (q w h : ℝ) (x : Fin 7→ℝ) : ℝ :=
  (1/2:ℝ)*∑ i, ∑ j, mass q i*mass q j*density q w h i j*cosine w h i j*(x i-x j)^2

noncomputable def coordinates (h : ℝ) (x : Fin 7→ℝ) : Fin 6→ℝ :=
  ![(x 0+x 1)/2-x 6,(x 2+x 3)/2-x 6,(x 4+x 5)/2-x 6,
    (x 1-x 0)/h,(x 3-x 2)/h,(x 5-x 4)/h]

theorem displacement_coordinates {h : ℝ} (hh : h≠0) (x : Fin 7→ℝ) (i : Fin 7) :
    displacement h (coordinates h x) i=x i-x 6 := by
  fin_cases i <;> simp [displacement,coordinates,groupValue,breathing]
  all_goals field_simp
  all_goals ring

theorem quotient_eq_fullForm {h : ℝ} (hh : h≠0) (q w : ℝ) (x : Fin 7→ℝ) :
    quotient q w h x=fullForm q w h (coordinates h x) := by
  unfold quotient fullForm
  simp_rw [displacement_coordinates hh]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem coordinates_nonzero {h : ℝ} (hh : h≠0) (x : Fin 7→ℝ)
    (hx : ∃ i j, x i≠x j) : ∃ k, coordinates h x k≠0 := by
  by_contra hn
  push_neg at hn
  have hc : coordinates h x=fun _=>0 := funext hn
  have he (i : Fin 7) : x i=x 6 := by
    have hid := displacement_coordinates hh x i
    rw [hc] at hid
    have hz : displacement h (fun _=>0) i=0 := by
      fin_cases i <;> simp [displacement,groupValue,breathing]
    rw [hz] at hid
    linarith
  obtain ⟨i,j,hij⟩ := hx
  exact hij ((he i).trans (he j).symm)

theorem eventually_quotient_positive {q w : ℝ} (hq : 0 < q)
    (hP : 0 < S7Corner.f q w+S7Corner.e q w) (hM : 0 < S7Corner.f q w-S7Corner.e q w)
    (hB : 0 < S7Corner.b33 q w*(S7Corner.f q w-S7Corner.e q w)-
      S7Corner.f q w*(S7Corner.f q w+S7Corner.e q w)) :
    ∀ᶠ h in 𝓝 (0:ℝ), h≠0 → ∀ x : Fin 7→ℝ, (∃ i j, x i≠x j) → 0 < quotient q w h x := by
  have he : ∀ᶠ h in 𝓝 (0:ℝ), ∀ y : Fin 6→ℝ, (∃ i, y i≠0) → 0 < fullScaledForm q w h y := by
    apply FiniteQuadraticGap.eventually_positive (fullScaledForm q w)
      (fullScaledForm_joint_continuousAt hq w) (fullScaledForm_smul q w)
    intro y hy
    rw [fullScaledForm_zero hq,preScaledForm_zero hq]
    exact leading_positive hq hP hM hB y hy
  filter_upwards [he] with h hh hn x hx
  rw [quotient_eq_fullForm hn,fullForm_eq_scaled hq]
  exact mul_pos (sq_pos_of_ne_zero hn) (hh _ (coordinates_nonzero hn x hx))

end KuramotoCore.S7Analytic

#print axioms KuramotoCore.S7Analytic.eventually_quotient_positive
