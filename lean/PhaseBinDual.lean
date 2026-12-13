import CutPhaseMasses
import PhysicalDualEnvelope
import StrayWeights

open scoped BigOperators

namespace KuramotoCore.Round12.PhysicalDual

theorem phaseBinCount_nonneg {n m : ℕ} (label : Fin n → Fin m) (l : Fin m) :
    0≤phaseBinCount label l := by unfold phaseBinCount; positivity

theorem phaseBinCount_sum {n m : ℕ} (label : Fin n → Fin m) :
    (∑ l,phaseBinCount label l)=(n : ℝ) := by
  have hh := label_single_kernel_sum label (fun _ => (1 : ℝ))
  simpa using hh.symm

theorem normalized_phase_masses {n m : ℕ} (hn : 0<n) (label : Fin n → Fin m) :
    (∀ l,0≤phaseBinCount label l/(n : ℝ)) ∧
      (∑ l,phaseBinCount label l/(n : ℝ))=1 := by
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  constructor
  · intro l
    exact div_nonneg (phaseBinCount_nonneg label l) (le_of_lt hnR)
  · rw [← Finset.sum_div,phaseBinCount_sum,div_self (ne_of_gt hnR)]

/-- A joint physical dual with bin-constant fields keeps the same vertex
mass vector in every capacity product. Angular variation enters only through
the supplied pointwise envelope. -/
theorem localMinimum_phase_bin_envelope {n m r : ℕ} (hn : 0<n)
    (G : Graph n) [DecidableRel G.Adj] {θ : Phase n} (h : IsLocalMinimum G θ)
    (label : Fin n → Fin m) (a f : Fin m → ℝ) (v : Fin r → Fin m → ℝ)
    (μ : ℝ) (ha : ∀ l,0≤a l) (hD : ∀ i,μ*(n : ℝ)≤(G.degree i : ℝ)+1)
    (M : Fin m → Fin m → ℝ) (hM : ∀ l k,0≤M l k)
    (hK : ∀ i j,kernel θ (fun i=>a (label i)) (fun i=>f (label i))
      (fun s i=>v s (label i)) i j≤M (label i) (label j)) :
    let x := fun l=>phaseBinCount label l/(n : ℝ)
    2*μ*(∑ l,x l*a l)≤∑ l,∑ k,x l*x k*M l k := by
  dsimp only
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have hh := localMinimum_dual_envelope G h (fun i=>a (label i))
    (fun i=>f (label i)) (fun s i=>v s (label i)) (μ*(n : ℝ))
    (fun i=>ha (label i)) hD (fun i j=>M (label i) (label j))
    (fun i j=>hM (label i) (label j)) hK
  rw [label_single_kernel_sum,label_pair_kernel_sum] at hh
  have hdiv := div_le_div_of_nonneg_right hh (sq_nonneg (n : ℝ))
  have hleft : (2*(μ*(n : ℝ))*(∑ l,phaseBinCount label l*a l))/(n : ℝ)^2=
      2*μ*(∑ l,phaseBinCount label l/(n : ℝ)*a l) := by
    have he : (∑ l,phaseBinCount label l/(n : ℝ)*a l)=
        (∑ l,phaseBinCount label l*a l)/(n : ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro l _hl
      ring
    rw [he]
    field_simp [ne_of_gt hnR]
    ring
  have hright : (∑ l,∑ k,phaseBinCount label l*phaseBinCount label k*M l k)/(n : ℝ)^2=
      ∑ l,∑ k,(phaseBinCount label l/(n : ℝ))*(phaseBinCount label k/(n : ℝ))*M l k := by
    simp only [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro l _hl
    apply Finset.sum_congr rfl
    intro k _hk
    simp only [div_eq_mul_inv,inv_pow]
    ring
  rw [hleft,hright] at hdiv
  exact hdiv

theorem scalar_kernel_angular_error {r : ℕ} (A F x y δ : ℝ) (w : Fin r → ℝ)
    (hδ : |x-y|≤δ) :
    |(A+F*Real.sin x+∑ s,Real.cos x*(w s)^2)-
      (A+F*Real.sin y+∑ s,Real.cos y*(w s)^2)|≤
      δ*(|F|+∑ s,(w s)^2) := by
  have hs := (TinyTrial.sin_difference_le x y).trans hδ
  have hc := (QuarterOffsets.cos_difference_le x y).trans hδ
  have hW : 0≤∑ s,(w s)^2 := Finset.sum_nonneg (fun s _=>sq_nonneg _)
  have he : (A+F*Real.sin x+∑ s,Real.cos x*(w s)^2)-
      (A+F*Real.sin y+∑ s,Real.cos y*(w s)^2)=
      F*(Real.sin x-Real.sin y)+(Real.cos x-Real.cos y)*(∑ s,(w s)^2) := by
    rw [← Finset.mul_sum,← Finset.mul_sum]
    ring
  rw [he]
  calc
    _ ≤ |F*(Real.sin x-Real.sin y)|+
      |(Real.cos x-Real.cos y)*(∑ s,(w s)^2)| := abs_add _ _
    _ = |F| * |Real.sin x-Real.sin y|+
      |Real.cos x-Real.cos y| * (∑ s,(w s)^2) := by
      rw [abs_mul,abs_mul,abs_of_nonneg hW]
    _ ≤ |F| * δ+δ*(∑ s,(w s)^2) := add_le_add
      (mul_le_mul_of_nonneg_left hs (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hc hW)
    _ = _ := by ring

theorem scalar_clipped_angular_majorant {r : ℕ} (A F x y δ : ℝ) (w : Fin r → ℝ)
    (hδ : |x-y|≤δ) :
    max (A+F*Real.sin x+∑ s,Real.cos x*(w s)^2) 0≤
      max (A+F*Real.sin y+∑ s,Real.cos y*(w s)^2) 0+
      δ*(|F|+∑ s,(w s)^2) := by
  have he := scalar_kernel_angular_error A F x y δ w hδ
  have hδ0 : 0≤δ := (abs_nonneg _).trans hδ
  have he0 : 0≤δ*(|F|+∑ s,(w s)^2) := mul_nonneg hδ0
    (add_nonneg (abs_nonneg _) (Finset.sum_nonneg (fun s _=>sq_nonneg _)))
  apply max_le
  · have hupper := (abs_le.mp he).2
    have hm := le_max_left (A+F*Real.sin y+∑ s,Real.cos y*(w s)^2) 0
    linarith
  · exact add_nonneg (le_max_right _ _) he0

end KuramotoCore.Round12.PhysicalDual

#print axioms KuramotoCore.Round12.PhysicalDual.localMinimum_phase_bin_envelope
#print axioms KuramotoCore.Round12.PhysicalDual.scalar_clipped_angular_majorant
