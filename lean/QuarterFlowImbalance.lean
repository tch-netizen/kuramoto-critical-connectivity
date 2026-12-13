import QuarterRepairTargets

open scoped BigOperators

noncomputable section

namespace KuramotoCore.QuarterRepair

theorem minimum_total_deficit {m : ℕ} (p q : Fin m → ℝ) (δ : ℝ)
    (hδ : 0≤δ) (hnear : ∀ i,|p i-q i|≤δ) :
    (0≤(∑ i,p i)-(∑ i,min (p i) (q i)) ∧
      (∑ i,p i)-(∑ i,min (p i) (q i))≤δ*(m : ℝ)) ∧
    (0≤(∑ i,q i)-(∑ i,min (p i) (q i)) ∧
      (∑ i,q i)-(∑ i,min (p i) (q i))≤δ*(m : ℝ)) := by
  have hp (i : Fin m) : 0≤p i-min (p i) (q i) ∧ p i-min (p i) (q i)≤δ := by
    refine ⟨sub_nonneg.mpr (min_le_left _ _),?_⟩
    have hh := le_min (show p i-δ≤p i by linarith only [hδ])
      (show p i-δ≤q i by linarith only [(abs_le.mp (hnear i)).2])
    linarith only [hh]
  have hq (i : Fin m) : 0≤q i-min (p i) (q i) ∧ q i-min (p i) (q i)≤δ := by
    refine ⟨sub_nonneg.mpr (min_le_right _ _),?_⟩
    have hh := le_min (show q i-δ≤p i by linarith only [(abs_le.mp (hnear i)).1])
      (show q i-δ≤q i by linarith only [hδ])
    linarith only [hh]
  have hs (r : Fin m → ℝ) (h : ∀ i,0≤r i ∧ r i≤δ) :
      0≤∑ i,r i ∧ (∑ i,r i)≤δ*(m : ℝ) := by
    constructor
    · exact Finset.sum_nonneg (fun i _ => (h i).1)
    · calc
        _ ≤ ∑ _i : Fin m,δ := Finset.sum_le_sum (fun i _ => (h i).2)
        _ = _ := by simp; ring
  have hp' := hs (fun i => p i-min (p i) (q i)) hp
  have hq' := hs (fun i => q i-min (p i) (q i)) hq
  simp only [Finset.sum_sub_distrib] at hp' hq'
  exact ⟨hp',hq'⟩

theorem neighbor_minimum_totals {m n : ℕ} (p q : Fin m → ℝ) (r s : Fin n → ℝ)
    (δ N : ℝ) (hδ : 0≤δ) (hm : (m : ℝ)≤N) (hn : (n : ℝ)≤N)
    (hp : ∀ i,|p i-q i|≤δ) (hr : ∀ j,|r j-s j|≤δ)
    (hflow : (∑ i,p i)=(∑ j,s j)) :
    |(∑ i,min (p i) (q i))-(∑ j,min (r j) (s j))|≤δ*N := by
  have h1 := minimum_total_deficit p q δ hδ hp
  have h2 := minimum_total_deficit r s δ hδ hr
  have hm' := mul_le_mul_of_nonneg_left hm hδ
  have hn' := mul_le_mul_of_nonneg_left hn hδ
  apply abs_le.mpr
  constructor <;> linarith only [h1.1.1,h1.1.2,h2.2.1,h2.2.2,hflow,hm',hn']

theorem four_cycle_spread (M : Fin 4 → ℝ) (K : ℝ) (hK : 0≤K)
    (hneigh : ∀ j,|M j-M (j+1)|≤K) : ∀ j k,M j-M k≤2*K := by
  have h0 := abs_le.mp (hneigh 0)
  have h1 := abs_le.mp (hneigh 1)
  have h2 := abs_le.mp (hneigh 2)
  have h3 := abs_le.mp (hneigh 3)
  change -K≤M 0-M 1 ∧ M 0-M 1≤K at h0
  change -K≤M 1-M 2 ∧ M 1-M 2≤K at h1
  change -K≤M 2-M 3 ∧ M 2-M 3≤K at h2
  change -K≤M 3-M 0 ∧ M 3-M 0≤K at h3
  have hrepr : M=![M 0,M 1,M 2,M 3] := by
    funext j
    fin_cases j <;> rfl
  intro j k
  rw [hrepr]
  fin_cases j <;> fin_cases k <;> norm_num <;>
    linarith only [hK,h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]

/-- Edge-flow reciprocity and pointwise imbalance control the spread of the
four minimum-degree totals by the diameter2 of the quarter cycle. -/
theorem four_group_minimum_spread (N : Fin 4 → ℕ)
    (p q : (j : Fin 4) → Fin (N j) → ℝ) (δ T : ℝ)
    (hδ : 0≤δ) (hT : 0≤T) (hsize : ∀ j,(N j : ℝ)≤T)
    (hnear : ∀ j i,|p j i-q j i|≤δ)
    (hflow : ∀ j,(∑ i,p j i)=(∑ i,q (j+1) i)) :
    ∀ j k,(∑ i,min (p j i) (q j i))-(∑ i,min (p k i) (q k i))≤2*δ*T := by
  have hneigh (j : Fin 4) :
      |(∑ i,min (p j i) (q j i))-(∑ i,min (p (j+1) i) (q (j+1) i))|≤δ*T :=
    neighbor_minimum_totals (p j) (q j) (p (j+1)) (q (j+1)) δ T hδ
      (hsize j) (hsize (j+1)) (hnear j) (hnear (j+1)) (hflow j)
  have hh := four_cycle_spread (fun j => ∑ i,min (p j i) (q j i)) (δ*T)
    (mul_nonneg hδ hT) hneigh
  intro j k
  nlinarith only [hh j k]

end KuramotoCore.QuarterRepair

end

#print axioms KuramotoCore.QuarterRepair.four_group_minimum_spread
