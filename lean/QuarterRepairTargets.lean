import DenseBipartiteDeletion

open scoped BigOperators

noncomputable section

namespace KuramotoCore.QuarterRepair

def commonTarget {m : ℕ} (p q : Fin m → ℝ) (F : ℝ) (i : Fin m) : ℝ :=
  min (p i) (q i)-((∑ j,min (p j) (q j))-F)/(m : ℝ)

theorem commonTarget_sum {m : ℕ} (hm : 0<m) (p q : Fin m → ℝ) (F : ℝ) :
    (∑ i,commonTarget p q F i)=F := by
  have hmR : (m : ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hm)
  unfold commonTarget
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem commonTarget_bounds {m : ℕ} (hm : 0<m) (p q : Fin m → ℝ)
    (F δ D : ℝ) (hδ : 0≤δ)
    (hnear : ∀ i,|p i-q i|≤δ)
    (hF : F≤∑ i,min (p i) (q i))
    (hD : (∑ i,min (p i) (q i))≤F+D) (i : Fin m) :
    (0≤p i-commonTarget p q F i ∧ p i-commonTarget p q F i≤δ+D/(m : ℝ)) ∧
    (0≤q i-commonTarget p q F i ∧ q i-commonTarget p q F i≤δ+D/(m : ℝ)) := by
  have hmR : (0 : ℝ)<m := by exact_mod_cast hm
  have hp : 0≤p i-min (p i) (q i) ∧ p i-min (p i) (q i)≤δ := by
    refine ⟨sub_nonneg.mpr (min_le_left _ _),?_⟩
    have hh : p i-δ≤min (p i) (q i) := le_min (by linarith only [hδ])
      (by linarith only [(abs_le.mp (hnear i)).2])
    linarith only [hh]
  have hq : 0≤q i-min (p i) (q i) ∧ q i-min (p i) (q i)≤δ := by
    refine ⟨sub_nonneg.mpr (min_le_right _ _),?_⟩
    have hh : q i-δ≤min (p i) (q i) := le_min
      (by linarith only [(abs_le.mp (hnear i)).1]) (by linarith only [hδ])
    linarith only [hh]
  have hc0 : 0≤((∑ j,min (p j) (q j))-F)/(m : ℝ) :=
    div_nonneg (sub_nonneg.mpr hF) hmR.le
  have hc1 : ((∑ j,min (p j) (q j))-F)/(m : ℝ)≤D/(m : ℝ) :=
    div_le_div_of_nonneg_right (by linarith only [hD]) hmR.le
  unfold commonTarget
  constructor <;> constructor <;> linarith only [hp.1,hp.2,hq.1,hq.2,hc0,hc1]

theorem four_totals_common_floor (M : Fin 4 → ℝ) (D : ℝ)
    (hspread : ∀ j k,M j-M k≤D) :
    ∃ F : ℝ,∀ j,F≤M j ∧ M j≤F+D := by
  let F := min (min (M 0) (M 1)) (min (M 2) (M 3))
  refine ⟨F,?_⟩
  intro j
  constructor
  · fin_cases j
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  · have hh : M j-D≤F := by
      apply le_min <;> apply le_min
      all_goals linarith only [hspread j 0,hspread j 1,hspread j 2,hspread j 3]
    linarith only [hh]

/-- Four groups with nearly matching adjacent degrees admit common target
marginals. The spread of their minimum-degree totals remains explicit. -/
theorem four_group_targets (N : Fin 4 → ℕ) (hN : ∀ j,0<N j)
    (p q : (j : Fin 4) → Fin (N j) → ℝ) (δ D : ℝ) (hδ : 0≤δ)
    (hnear : ∀ j i,|p j i-q j i|≤δ)
    (hspread : ∀ j k,(∑ i,min (p j i) (q j i))-(∑ i,min (p k i) (q k i))≤D) :
    ∃ (F : ℝ) (t : (j : Fin 4) → Fin (N j) → ℝ),
      (∀ j,(∑ i,t j i)=F) ∧
      (∀ j i,(0≤p j i-t j i ∧ p j i-t j i≤δ+D/(N j : ℝ)) ∧
        (0≤q j i-t j i ∧ q j i-t j i≤δ+D/(N j : ℝ))) := by
  obtain ⟨F,hF⟩ := four_totals_common_floor (fun j => ∑ i,min (p j i) (q j i)) D hspread
  refine ⟨F,fun j => commonTarget (p j) (q j) F,?_,?_⟩
  · intro j
    exact commonTarget_sum (hN j) (p j) (q j) F
  · intro j i
    exact commonTarget_bounds (hN j) (p j) (q j) F δ D hδ (hnear j) (hF j).1 (hF j).2 i

theorem scaled_target_deficit {p t σ K : ℝ} (hσ0 : 0≤σ) (hσ1 : σ≤1)
    (hpt : 0≤p-t) (hbound : p-t≤K) :
    0≤σ*p-σ*t ∧ σ*p-σ*t≤K := by
  have h0 := mul_nonneg hσ0 hpt
  have h1 := mul_le_mul_of_nonneg_right hσ1 hpt
  constructor <;> nlinarith only [h0,h1,hbound]

/-- A conservative uniform conversion to the bipartite deletion interface.
If both quarter sizes are at least N/16, a total spread2ηN² and row errorηN
fit additional deletion marginals600η times the opposite quarter size. -/
theorem target_deficit_six_hundred (N nj nk η : ℝ)
    (hN : 0<N) (hη : 0≤η) (hj : N/16≤nj) (hk : N/16≤nk) :
    η*N+(2*η*N^2)/nj≤(600*η)*nk := by
  have hjpos : 0<nj := lt_of_lt_of_le (by positivity) hj
  have hdiv : (2*η*N^2)/nj≤32*η*N := by
    apply (div_le_iff₀ hjpos).mpr
    have hh := mul_le_mul_of_nonneg_left hj (show 0≤32*η*N by positivity)
    nlinarith only [hh]
  have hkbound := mul_le_mul_of_nonneg_left hk (show 0≤600*η by positivity)
  have hp := mul_nonneg hη hN.le
  nlinarith only [hdiv,hkbound,hp]

end KuramotoCore.QuarterRepair

end

#print axioms KuramotoCore.QuarterRepair.four_group_targets
#print axioms KuramotoCore.QuarterRepair.target_deficit_six_hundred
