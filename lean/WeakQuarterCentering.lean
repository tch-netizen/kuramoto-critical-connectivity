import WeakQuarterDecomposition

open scoped BigOperators

namespace KuramotoCore.Round12.WeakStray

open TinyTrial

theorem square_trig_shift (x c : ℝ) :
    |Real.cos (x-c)^2-Real.cos x^2|≤2*|c| ∧
    |Real.sin (x-c)^2-Real.sin x^2|≤2*|c| := by
  have hc : |Real.cos (x-c)-Real.cos x|≤|c| := by
    simpa only [show x-c-x= -c by ring,abs_neg] using QuarterOffsets.cos_difference_le (x-c) x
  have hs : |Real.sin (x-c)-Real.sin x|≤|c| := by
    simpa only [show x-c-x= -c by ring,abs_neg] using sin_difference_le (x-c) x
  constructor
  · simpa only [mul_one] using square_difference_bound (Real.cos (x-c)) (Real.cos x) 1 |c|
      (by norm_num) (abs_nonneg _) (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) hc
  · simpa only [mul_one] using square_difference_bound (Real.sin (x-c)) (Real.sin x) 1 |c|
      (by norm_num) (abs_nonneg _) (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) hs

theorem centered_main_bounds {n : ℕ} (hn : 0<n) (B : Finset (Fin n))
    (u : Phase n) (T : ℝ) (_hT : 0≤T) (hT1 : T≤1)
    (hU : (∑ i∈B,|u i|)≤T*(n : ℝ)/2)
    (hb : ((outside B).card : ℝ)≤T*(n : ℝ)/4) :
    0<B.card ∧ |center B u|≤T ∧
    (∑ i∈B,|u i-center B u|)≤T*(n : ℝ) ∧
    (∑ i∈B,(u i-center B u))=0 ∧
    variance B (fun i=>u i-center B u)≤∑ i,(u i)^2 := by
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have hc : ((outside B).card : ℝ)+(B.card : ℝ)=(n : ℝ) := by
    exact_mod_cast outside_card_add B
  have hTn := mul_le_mul_of_nonneg_right hT1 hnR.le
  have hBhalf : (n : ℝ)/2≤(B.card : ℝ) := by linarith only [hb,hc,hTn]
  have hBp : (0 : ℝ)<(B.card : ℝ) := by linarith only [hnR,hBhalf]
  have hBn : 0<B.card := by exact_mod_cast hBp
  have hmean : (B.card : ℝ)*|center B u|≤∑ i∈B,|u i| := by
    have hh := Finset.abs_sum_le_sum_abs (s:=B) (f:=u)
    rw [← center_mul B u hBn,abs_mul,abs_of_pos hBp] at hh
    exact hh
  have hshift : |center B u|≤T := by
    have hh := mul_le_mul_of_nonneg_right hBhalf (abs_nonneg (center B u))
    apply (mul_le_mul_left hnR).mp
    nlinarith only [hh,hmean,hU]
  have hL : (∑ i∈B,|u i-center B u|)≤2*(∑ i∈B,|u i|) := by
    calc
      _ ≤ ∑ i∈B,(|u i| + |center B u|) := Finset.sum_le_sum (fun i _=>abs_sub _ _)
      _ = (∑ i∈B,|u i|)+(B.card : ℝ)*|center B u| := by
        simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := by linarith only [hmean]
  exact ⟨hBn,hshift,by linarith only [hL,hU],center_sum_zero B u hBn,centered_variance_le B u hBn⟩

/-- Recentering the main offsets preserves a quantitatively weaker far-angle
gap. The same graph partition is retained; no empty annulus is assumed. -/
theorem recentered_cutoff_geometry {n : ℕ} (θ : Phase n) (α : ℝ)
    (B : Finset (Fin n)) (j : Fin n→Fin 4) (m : Fin n→ℤ) (u : Phase n)
    (hθ : ∀ i,θ i=α+QuarterSupport.angle (j i)+u i+(2*Real.pi)*(m i : ℝ))
    (ρ T : ℝ) (hρ : 0<ρ) (hρ1 : ρ≤1) (hT : T≤ρ^2/16)
    (hc : |center B u|≤T) (hu : ∀ i∈B,|u i|≤ρ)
    (hfar : ∀ i∈outside B,ρ^2/4≤Real.cos (θ i-α)^2 ∧ ρ^2/4≤Real.sin (θ i-α)^2) :
    (∀ i,θ i=(α+center B u)+QuarterSupport.angle (j i)+(u i-center B u)+
      (2*Real.pi)*(m i : ℝ)) ∧
    (∀ i∈B,|u i-center B u|≤2*ρ) ∧
    (∀ i∈outside B,ρ^2/8≤Real.cos (θ i-(α+center B u))^2 ∧
      ρ^2/8≤Real.sin (θ i-(α+center B u))^2) := by
  have hρsq : ρ^2≤ρ := by nlinarith only [hρ,hρ1]
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [hθ i]
    ring
  · intro i hi
    have hh := abs_sub (u i) (center B u)
    nlinarith only [hh,hu i hi,hc,hT,hρsq,hρ]
  · intro i hi
    have hh := square_trig_shift (θ i-α) (center B u)
    rw [show θ i-α-center B u=θ i-(α+center B u) by ring] at hh
    have hcos := (abs_le.mp hh.1).1
    have hsin := (abs_le.mp hh.2).1
    have hfi := hfar i hi
    constructor <;> nlinarith only [hcos,hsin,hfi.1,hfi.2,hc,hT]

end KuramotoCore.Round12.WeakStray

#print axioms KuramotoCore.Round12.WeakStray.centered_main_bounds
#print axioms KuramotoCore.Round12.WeakStray.recentered_cutoff_geometry
