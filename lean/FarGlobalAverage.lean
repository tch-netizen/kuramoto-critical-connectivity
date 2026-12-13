import FarGlobalTrial
import FarGlobalOrbit
import FarGlobalGauge

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.FarGlobal.Data

def shiftedOrbit (p : Data) (α x y : ℝ) : ℝ :=
  p.orbit (Real.cos (x-y)) (Real.sin (x-y)) (Real.cos (2*((x-α)+(y-α))))

/-- Signed correction for replacing the second phase by all its quarter rotations. -/
def discrepancy {n : ℕ} (p : Data) (α : ℝ) (θ : Phase n) : ℝ :=
  (∑ i,∑ j,p.shiftedClip α (θ i) (θ j)) - (∑ i,∑ j,p.shiftedOrbit α (θ i) (θ j))

theorem pointwise (p : Data) (hp : p.Valid) (hm : p.Masks) (α x y : ℝ) :
    p.shiftedOrbit α x y ≤
    p.g₀ + (p.g₁/2)*(Real.cos (4*(x-α))+Real.cos (4*(y-α))) +
      p.h₄*Real.cos (4*x-4*y) - p.h₈*Real.cos (8*x-8*y) - p.h₁₂*Real.cos (12*x-12*y) := by
  let D := Real.cos (2*((x-α)+(y-α)))
  have h₁ := p.orbit_le hp hm
    (show (Real.cos (x-y))^2+(Real.sin (x-y))^2=1 by
      rw [add_comm,Real.sin_sq_add_cos_sq]) (show -1≤D from Real.neg_one_le_cos _)
    (show D≤1 from Real.cos_le_one _)
  refine h₁.trans (le_of_eq ?_)
  have h₂ := Dz (x-α) (y-α)
  rw [show x-α-(y-α)=x-y by ring] at h₂
  have h₄ : 2*(2*(Real.cos (x-y))^2-1)^2-1 = Real.cos (4*x-4*y) := by
    rw [show 4*x-4*y=2*(2*(x-y)) by ring,Real.cos_two_mul,Real.cos_two_mul]
  dsimp only [M,D]
  rw [h₄,show 8*x-8*y=2*(4*x-4*y) by ring,Real.cos_two_mul (4*x-4*y),
    show 12*x-12*y=3*(4*x-4*y) by ring,Real.cos_three_mul (4*x-4*y)]
  linear_combination p.g₁ * h₂

theorem orbit_sum {n : ℕ} (p : Data) (hp : p.Valid) (hm : p.Masks)
    {θ : Phase n} {α R : ℝ} (hg : Gauge θ α R) :
    (∑ i,∑ j,p.shiftedOrbit α (θ i) (θ j)) ≤
      (n:ℝ)^2*(p.g₀ + p.g₁*R + p.h₄*R^2) -
      p.h₈*orderNormSq (fun i => 8*θ i) - p.h₁₂*orderNormSq (fun i => 12*θ i) := by
  refine (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum
    (fun j _ => p.pointwise hp hm α (θ i) (θ j)))).trans (le_of_eq ?_)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [sum_cos_sub_all (fun i => 4*θ i),sum_cos_sub_all (fun i => 8*θ i),
    sum_cos_sub_all (fun i => 12*θ i),hg.real,hg.norm]
  ring

theorem weight_sum {n : ℕ} (p : Data) {θ : Phase n} {α R : ℝ} (hg : Gauge θ α R) :
    (∑ i,p.weight (θ i-α)) = (n:ℝ)*(p.a₀+p.a₁*(1-R))/2 := by
  simp only [weight,← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [hg.real]
  ring

/-- Necessary imbalance for every graph and phase distribution, with no symmetry premise. -/
theorem discrepancy_lower {n : ℕ} (p : Data) (hp : p.Valid) (hm : p.Masks)
    (G : Graph n) [DecidableRel G.Adj] {θ : Phase n} (h : IsLocalMinimum G θ)
    (μ : ℝ) (hd : ∀ i, μ*(n:ℝ) ≤ (G.degree i:ℝ)+1)
    {α R : ℝ} (hg : Gauge θ α R) (hc : p.Covers R) :
    (n:ℝ)^2*(μ-433/625)*(p.a₀+p.a₁*(1-R)) +
      p.h₈*orderNormSq (fun i => 8*θ i) + p.h₁₂*orderNormSq (fun i => 12*θ i) ≤
        p.discrepancy α θ := by
  have h₁ := p.physical_clip hp G h α _ hd
  rw [p.weight_sum hg] at h₁
  have h₂ := p.orbit_sum hp hm hg
  unfold Covers at hc
  unfold discrepancy
  nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_left hc (sq_nonneg (n:ℝ))]

end KuramotoCore.Round12.FarGlobal.Data

end

#print axioms KuramotoCore.Round12.FarGlobal.Data.discrepancy_lower
