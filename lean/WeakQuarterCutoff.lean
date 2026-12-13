import PhysicalFarStrayActual
import QuarterOffsetBounds

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.WeakStray

open TinyTrial

def mainCutoff {n : ℕ} (u : Phase n) (ρ : ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i=>|u i|≤ρ)

theorem mainCutoff_bound {n : ℕ} (u : Phase n) (ρ : ℝ) (i : Fin n)
    (hi : i∈mainCutoff u ρ) : |u i|≤ρ := (Finset.mem_filter.mp hi).2

theorem outside_mainCutoff {n : ℕ} (u : Phase n) (ρ : ℝ) (i : Fin n)
    (hi : i∈outside (mainCutoff u ρ)) : ρ < |u i| := by
  simpa [outside,mainCutoff] using hi

theorem cutoff_markov {n : ℕ} (u : Phase n) (ρ : ℝ) (hρ : 0≤ρ) :
    ((outside (mainCutoff u ρ)).card : ℝ)*ρ^2≤∑ i,(u i)^2 := by
  calc
    _ = ∑ i∈outside (mainCutoff u ρ),ρ^2 := by simp
    _ ≤ ∑ i∈outside (mainCutoff u ρ),(u i)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hh := (outside_mainCutoff u ρ i hi).le
      nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (add_nonneg (abs_nonneg (u i)) hρ),sq_abs (u i)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _=>sq_nonneg (u i))

/-- Mean-square concentration yields simultaneously a small main L1 norm
and a small exceptional mass, with no empty-annulus premise. -/
theorem weak_square_cutoff_budget {n : ℕ} (hn : 0<n) (u : Phase n) (ρ T : ℝ)
    (hρ : 0<ρ) (hT : 0≤T) (hTρ : T≤ρ^2)
    (hS : (∑ i,(u i)^2)≤(T/2)^2*(n : ℝ)) :
    (∑ i∈mainCutoff u ρ,|u i|)≤T*(n : ℝ)/2 ∧
    ((outside (mainCutoff u ρ)).card : ℝ)≤T*(n : ℝ)/4 ∧
    ((∑ i∈mainCutoff u ρ,|u i|)+((outside (mainCutoff u ρ)).card : ℝ))/(n : ℝ)≤T := by
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have hU0 : 0≤∑ i∈mainCutoff u ρ,|u i| := Finset.sum_nonneg (fun i _=>abs_nonneg _)
  have hmain : variance (mainCutoff u ρ) u≤∑ i,(u i)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=>sq_nonneg (u i))
  have hC := abs_sum_sq_le_variance (mainCutoff u ρ) u
  have hNmain := mul_le_mul_of_nonneg_left (hmain.trans hS) hnR.le
  have hNT : 0≤T*(n : ℝ) := mul_nonneg hT hnR.le
  have hU : (∑ i∈mainCutoff u ρ,|u i|)≤T*(n : ℝ)/2 := by
    nlinarith only [hU0,hC,hNmain,hNT]
  have hM := cutoff_markov u ρ hρ.le
  have hρ2 : 0<ρ^2 := sq_pos_of_pos hρ
  have hscale := mul_le_mul_of_nonneg_right hTρ (mul_nonneg hT hnR.le)
  have hb : ((outside (mainCutoff u ρ)).card : ℝ)≤T*(n : ℝ)/4 := by
    apply (mul_le_mul_right hρ2).mp
    nlinarith only [hM,hS,hscale]
  refine ⟨hU,hb,?_⟩
  apply (div_le_iff₀ hnR).2
  linarith only [hU,hb,hNT]

theorem offset_square_le_double_sine (u : ℝ) (hu : |u|≤Real.pi/4) :
    u^2≤(Real.sin (2*u))^2 := by
  have hh := QuarterOffsets.offset_square_le_sine u hu
  have hp : Real.pi^2≤16 := by nlinarith only [Real.pi_pos,Real.pi_lt_four]
  have hm := mul_le_mul_of_nonneg_right hp (sq_nonneg (Real.sin (2*u)))
  nlinarith only [hh,hm]

theorem fourth_cosine_sine_square (v : ℝ) :
    (Real.sin (2*v))^2=(1-Real.cos (4*v))/2 := by
  rw [show 4*v=2*(2*v) by ring,Real.cos_two_mul]
  nlinarith only [Real.sin_sq_add_cos_sq (2*v)]

theorem cutoff_far_coordinates {n : ℕ} (θ : Phase n) (α : ℝ)
    (j : Fin n→Fin 4) (m : Fin n→ℤ) (u : Phase n)
    (hθ : ∀ i,θ i=α+QuarterSupport.angle (j i)+u i+(2*Real.pi)*(m i : ℝ))
    (hu : ∀ i,|u i|≤Real.pi/4) (ρ : ℝ) (hρ : 0≤ρ)
    (e : Fin n) (he : e∈outside (mainCutoff u ρ)) :
    ρ^2/4≤Real.cos (θ e-α)^2 ∧ ρ^2/4≤Real.sin (θ e-α)^2 := by
  have hfar := (outside_mainCutoff u ρ e he).le
  have hρu : ρ^2≤(u e)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hfar) (add_nonneg hρ (abs_nonneg (u e))),sq_abs (u e)]
  have hs := offset_square_le_double_sine (u e) (hu e)
  have hc := (QuarterOffsets.fourth_trig_of_decomposition θ α j m u hθ e).1
  have hid : (Real.sin (2*(θ e-α)))^2=(Real.sin (2*u e))^2 := by
    rw [fourth_cosine_sine_square,fourth_cosine_sine_square,hc]
  have hprod : ρ^2≤4*(Real.sin (θ e-α))^2*(Real.cos (θ e-α))^2 := by
    rw [← hid,Real.sin_two_mul] at hs
    nlinarith only [hρu,hs]
  have hunit := Real.sin_sq_add_cos_sq (θ e-α)
  have hsin : (Real.sin (θ e-α))^2≤1 := by nlinarith only [hunit,sq_nonneg (Real.cos (θ e-α))]
  have hcos : (Real.cos (θ e-α))^2≤1 := by nlinarith only [hunit,sq_nonneg (Real.sin (θ e-α))]
  have hsprod := mul_le_mul_of_nonneg_right hsin (sq_nonneg (Real.cos (θ e-α)))
  have hcprod := mul_le_mul_of_nonneg_right hcos (sq_nonneg (Real.sin (θ e-α)))
  constructor <;> nlinarith only [hprod,hsprod,hcprod]

end KuramotoCore.Round12.WeakStray

end

#print axioms KuramotoCore.Round12.WeakStray.weak_square_cutoff_budget
#print axioms KuramotoCore.Round12.WeakStray.cutoff_far_coordinates
