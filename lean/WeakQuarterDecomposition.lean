import WeakQuarterCutoff

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.WeakStray

open TinyTrial

def cutoffTolerance (ρ η : ℝ) : ℝ := η*(ρ^2/4)^3/10000000

theorem cutoffTolerance_formula (ρ η : ℝ) :
    cutoffTolerance ρ η=η*ρ^6/640000000 := by unfold cutoffTolerance;ring

theorem cutoffTolerance_bounds (ρ η : ℝ) (hρ : 0<ρ) (hρ1 : ρ≤1)
    (hη : 0<η) (hη1 : η≤1) :
    0<cutoffTolerance ρ η ∧ cutoffTolerance ρ η≤ρ^2 := by
  have hρ2 : ρ^2≤1 := by nlinarith only [hρ,hρ1]
  have hj0 : 0≤ρ^2/4 := by positivity
  have hj1 : ρ^2/4≤1 := by nlinarith only [hρ2]
  have hj2 : (ρ^2/4)^2≤1 := by nlinarith only [hj0,hj1]
  have hj3 : (ρ^2/4)^3≤ρ^2/4 := by
    nlinarith only [mul_le_mul_of_nonneg_left hj2 hj0]
  have hηj := mul_le_mul_of_nonneg_right hη1 (pow_nonneg hj0 3)
  unfold cutoffTolerance
  constructor
  · positivity
  · nlinarith only [hj3,hηj,sq_nonneg ρ]

/-- A small fourth-harmonic deficit provides an exact circular decomposition
whose main width and exceptional far-angle gap are explicit. This statement
is purely geometric and applies to arbitrary finite phase configurations. -/
theorem exists_weak_quarter_decomposition {n : ℕ} (hn : 0<n) (θ : Phase n)
    (ρ η : ℝ) (hρ : 0<ρ) (hρ1 : ρ≤1) (hη : 0<η) (hη1 : η≤1)
    (hdef : (n : ℝ)-Real.sqrt (orderNormSq (fun i=>4*θ i))≤
      (cutoffTolerance ρ η)^2*(n : ℝ)/2) :
    ∃ α : ℝ,∃ j : Fin n→Fin 4,∃ m : Fin n→ℤ,∃ u : Phase n,
      (∀ i,|u i|≤Real.pi/4) ∧
      (∀ i,θ i=α+QuarterSupport.angle (j i)+u i+(2*Real.pi)*(m i : ℝ)) ∧
      (∑ i,(u i)^2)≤(cutoffTolerance ρ η/2)^2*(n : ℝ) ∧
      (∀ i∈mainCutoff u ρ,|u i|≤ρ) ∧
      (∑ i∈mainCutoff u ρ,|u i|)≤cutoffTolerance ρ η*(n : ℝ)/2 ∧
      ((outside (mainCutoff u ρ)).card : ℝ)≤cutoffTolerance ρ η*(n : ℝ)/4 ∧
      ((∑ i∈mainCutoff u ρ,|u i|)+((outside (mainCutoff u ρ)).card : ℝ))/(n : ℝ)≤
        η*(ρ^2/4)^3/10000000 ∧
      (∀ e∈outside (mainCutoff u ρ),ρ^2/4≤Real.cos (θ e-α)^2 ∧
        ρ^2/4≤Real.sin (θ e-α)^2) := by
  obtain ⟨α,j,m,u,hu,hθ,_hzero,hsum⟩ := QuarterOffsets.exists_aligned_decomposition θ
  have htol := cutoffTolerance_bounds ρ η hρ hρ1 hη hη1
  have hnr : (0 : ℝ)≤n := Nat.cast_nonneg _
  have hroot := Real.sq_sqrt (orderNormSq_nonneg (fun i=>4*θ i))
  have hroot0 := Real.sqrt_nonneg (orderNormSq (fun i=>4*θ i))
  have hrootN : Real.sqrt (orderNormSq (fun i=>4*θ i))≤(n : ℝ) := by
    nlinarith only [hroot,hroot0,hnr,orderNormSq_le_card_sq (fun i=>4*θ i)]
  have hvar := QuarterOffsets.offset_square_sum_le u
    (Real.sqrt (orderNormSq (fun i=>4*θ i))) hu hsum
  have hpi : Real.pi^2≤16 := by nlinarith only [Real.pi_pos,Real.pi_lt_four]
  have hp := mul_le_mul_of_nonneg_right hpi (sub_nonneg.mpr hrootN)
  have hS : (∑ i,(u i)^2)≤(cutoffTolerance ρ η/2)^2*(n : ℝ) := by
    nlinarith only [hvar,hp,hdef]
  have hcut := weak_square_cutoff_budget hn u ρ (cutoffTolerance ρ η) hρ htol.1.le htol.2 hS
  refine ⟨α,j,m,u,hu,hθ,hS,?_,hcut.1,hcut.2.1,hcut.2.2,?_⟩
  · exact fun i hi=>mainCutoff_bound u ρ i hi
  · exact fun e he=>cutoff_far_coordinates θ α j m u hθ hu ρ hρ.le e he

end KuramotoCore.Round12.WeakStray

end

#print axioms KuramotoCore.Round12.WeakStray.exists_weak_quarter_decomposition
