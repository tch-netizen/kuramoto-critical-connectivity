import QuarterMassBounds
import QuarterOffsetBounds
import FourthMomentNinety
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Real.Pi.Bounds

open scoped BigOperators

namespace KuramotoCore.Round12

/-- A deliberately generous quantitative localization regime, obtained from
the physical local-minimum hypotheses and the verified fourth-moment bound.
This is not yet an exclusion or a universal synchronization threshold. -/
theorem localMinimum_tiny_quarter_localization {n : ℕ} (hn : 2 ≤ n)
    (G : Graph n) {θ : Phase n} (h : IsLocalMinimum G θ) (hns : ¬ Synchronous θ)
    (hG : (3/4:ℝ)-1/10000000000000000 ≤ connectivity G) :
    ∃ α : ℝ, ∃ j : Fin n → Fin 4, ∃ m : Fin n → ℤ, ∃ u : Phase n,
      (∀ a, |u a| ≤ Real.pi/4) ∧
      (∀ a, θ a = α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ)) ∧
      (∑ a, Real.sin (4*u a))=0 ∧
      (∑ a, (u a)^2) ≤ (45/10000000000000000:ℝ)*(n:ℝ) ∧
      (∑ a, |u a|) ≤ (7/100000000:ℝ)*(n:ℝ) ∧
      (∀ l : Fin 4,
        |4*((Finset.univ.filter (fun a => j a=l)).card:ℝ)-(n:ℝ)| ≤
          (1/1000000:ℝ)*(n:ℝ)) ∧
      ((Finset.univ.filter (fun a => (1/100:ℝ) < |u a|)).card:ℝ) ≤
        (1/50000000000:ℝ)*(n:ℝ) := by
  classical
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hconc := localMinimum_nearQuarter_concentration_nine hn G
    (1/10000000000000000) (by norm_num) (by norm_num) hG h hns
  have hfour := localMinimum_fourth_deficit_ninety hn G
    (1/10000000000000000) (by norm_num) (by norm_num) hG h hns
  obtain ⟨α,j,m,u,hu,hθ,hsin,hsum⟩ := QuarterOffsets.exists_aligned_decomposition θ
  let r := Real.sqrt (orderNormSq (fun a => 4*θ a))
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrsq : r^2=orderNormSq (fun a => 4*θ a) := Real.sq_sqrt (orderNormSq_nonneg _)
  have hrN : r ≤ (n:ℝ) := by
    have he := orderNormSq_le_card_sq (fun a => 4*θ a)
    nlinarith
  have hdef : (n:ℝ)-r ≤ (90/10000000000000000:ℝ)*(n:ℝ) := by
    have hx := mul_nonneg hr0 (sub_nonneg.mpr hrN)
    have hs : (n:ℝ)*((n:ℝ)-r) ≤
        (n:ℝ)*((90/10000000000000000:ℝ)*(n:ℝ)) := by nlinarith
    exact (mul_le_mul_left hn0).mp hs
  have henergy : (∑ a, (Real.sin (2*u a))^2) ≤
      (45/10000000000000000:ℝ)*(n:ℝ) := by
    change (∑ a, (Real.sin (2*u a))^2) = ((n:ℝ)-r)/2 at hsum
    linarith
  have hU2 : (∑ a, (u a)^2) ≤ (45/10000000000000000:ℝ)*(n:ℝ) := by
    have he := QuarterOffsets.offset_square_sum_le u r hu hsum
    have hp2 : Real.pi^2 ≤ 16 := by nlinarith [Real.pi_lt_four,Real.pi_pos]
    have hp := mul_le_mul_of_nonneg_right hp2 (sub_nonneg.mpr hrN)
    nlinarith
  have hU : (∑ a, |u a|) ≤ (7/100000000:ℝ)*(n:ℝ) := by
    have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun a : Fin n => |u a|) (fun _ => (1:ℝ))
    simp only [mul_one,sq_abs,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one] at hc
    have hs := mul_le_mul_of_nonneg_right hU2 hn0.le
    have hz : 0 ≤ (∑ a, |u a|) := Finset.sum_nonneg (fun a _ => abs_nonneg _)
    nlinarith
  have hM1 : Real.sqrt (orderNormSq θ) ≤ (3/100000000:ℝ)*(n:ℝ) := by
    have hsq := Real.sq_sqrt (orderNormSq_nonneg θ)
    have h0 := Real.sqrt_nonneg (orderNormSq θ)
    have h2 := orderNormSq_nonneg (fun a => 2*θ a)
    nlinarith
  have hM2 : Real.sqrt (orderNormSq (fun a => 2*θ a)) ≤ (3/100000000:ℝ)*(n:ℝ) := by
    have hsq := Real.sq_sqrt (orderNormSq_nonneg (fun a => 2*θ a))
    have h0 := Real.sqrt_nonneg (orderNormSq (fun a => 2*θ a))
    have h1 := orderNormSq_nonneg θ
    nlinarith
  refine ⟨α,j,m,u,hu,hθ,hsin,hU2,hU,?_,?_⟩
  · intro l
    have he := QuarterOffsets.group_card_error θ α j m u hθ l
    linarith
  · have he := QuarterOffsets.stray_card_bound u (1/100) (by norm_num) hu
    have hsinlow : (19/1000:ℝ) ≤ Real.sin (2*(1/100:ℝ)) := by
      have ht := abs_sin_sub_identity_le_cube (2*(1/100:ℝ))
      norm_num only [show 2*(1/100:ℝ)=1/50 by norm_num,
        abs_of_pos (by norm_num : (0:ℝ)<1/50)] at ht ⊢
      have hh := (abs_le.mp ht).1
      norm_num at hh
      linarith only [hh]
    have hsin2 : (361/1000000:ℝ) ≤ (Real.sin (2*(1/100:ℝ)))^2 := by
      nlinarith only [hsinlow]
    have hc0 : (0:ℝ) ≤ ((Finset.univ.filter (fun a => (1/100:ℝ) < |u a|)).card:ℝ) :=
      Nat.cast_nonneg _
    have hp := mul_le_mul_of_nonneg_left hsin2 hc0
    nlinarith only [hp,he,henergy,hn0]

end KuramotoCore.Round12

#print axioms KuramotoCore.Round12.localMinimum_tiny_quarter_localization
