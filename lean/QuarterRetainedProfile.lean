import QuarterRepairWeightBounds
import FourWeightedVariance

open scoped BigOperators

namespace KuramotoCore.QuarterRepair

open Round12.TinyTrial

theorem retained_grouped_sum {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4) (f : Phase n) :
    (∑ l,∑ a : retainedQuarterVertices B j l,f a.val)=∑ a ∈ B,f a := by
  classical
  simp_rw [retainedQuarter_function_sum B j]
  simp only [group,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

noncomputable def repairedProfileEnergy {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4)
    (u : Phase n)
    (V : (l : Fin 4) → retainedQuarterVertices B j l → retainedQuarterVertices B j (l+1) → ℝ)
    (F : ℝ) : ℝ :=
  ∑ l,∑ a,repairedDegree B j V l a*(u a.val-repairedWeightedMean B j u V l/F)^2

theorem retained_profile_energy_lower {n : ℕ} (B : Finset (Fin n)) (hB : 0<B.card)
    (j : Fin n → Fin 4) (u : Phase n)
    (V : (l : Fin 4) → retainedQuarterVertices B j l → retainedQuarterVertices B j (l+1) → ℝ)
    (F d E : ℝ) (hF : 0<F) (hd : 0≤d) (hE : 0≤E)
    (hs : ∀ l,(∑ a,repairedDegree B j V l a)=F)
    (hdegree : ∀ l a,d≤repairedDegree B j V l a)
    (hmeans : ∀ l,|repairedWeightedMean B j u V l-repairedWeightedMean B j u V 0|≤E) :
    d*variance B (fun a => u a-center B u)-4*E^2/F≤repairedProfileEnergy B j u V F := by
  classical
  let A := retainedQuarterVertices B j
  let ρ := repairedDegree B j V
  let c := center B u
  let w := fun (l : Fin 4) (a : A l) => u a.val-c
  let M := fun l => repairedWeightedMean B j u V l-c*F
  have hz : (∑ l,∑ a,w l a)=0 := by
    have hh := (retained_grouped_sum B j (fun a => u a-c)).trans (center_sum_zero B u hB)
    exact hh
  have hM : ∀ l,(∑ a,ρ l a*w l a)=M l := by
    intro l
    dsimp [ρ,w,M]
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hs]
    have he : (∑ a,repairedDegree B j V l a*u a.val)=repairedWeightedMean B j u V l := by
      unfold repairedWeightedMean repairedDegree
      apply Finset.sum_congr rfl
      intro a _ha
      ring
    rw [he]
    ring
  have hm : ∀ l,|M l-M 0|≤E := by
    intro l
    have he : M l-M 0=repairedWeightedMean B j u V l-repairedWeightedMean B j u V 0 := by
      dsimp [M]
      ring
    rw [he]
    exact hmeans l
  have hh := four_weighted_centered_energy_lower A ρ w M F d E hF hd hE hdegree hz hs hM hm
  have hv : (∑ l,∑ a,(w l a)^2)=variance B (fun a => u a-c) := by
    change (∑ l,∑ a : retainedQuarterVertices B j l,(u a.val-c)^2)=_
    exact retained_grouped_sum B j (fun a => (u a-c)^2)
  have he (l : Fin 4) (a : A l) : w l a-M l/F=u a.val-repairedWeightedMean B j u V l/F := by
    dsimp [w,M]
    field_simp
    ring
  rw [hv] at hh
  simp_rw [he] at hh
  exact hh

/-- A finite repaired profile retains a definite fraction of the physical
phase-square norm. Explicit degree and total-flow floors control division. -/
theorem physical_repaired_profile_energy_lower {n : ℕ} (hn : 0<n) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (ε : ℝ) (hε : 0<ε) (hsmall : ε≤1/1000000000) (hu : ∀ a,|u a|≤ε)
    (hzero : (∑ a,u a)=0)
    (V : (l : Fin 4) → retainedQuarterVertices (oppositeGoodSet G j ε) j l →
      retainedQuarterVertices (oppositeGoodSet G j ε) j (l+1) → ℝ)
    (F : ℝ) (hF : (n : ℝ)^2/1024≤F)
    (hs : ∀ l,(∑ a,repairedDegree (oppositeGoodSet G j ε) j V l a)=F)
    (hdegree : ∀ l a,(n : ℝ)/64≤repairedDegree (oppositeGoodSet G j ε) j V l a)
    (hV : ∀ l a b,V l a b≤edge G a.val b.val)
    (hretain : ∀ l a b,(1-48000*ε)*edge G a.val b.val≤V l a b)
    (hbalance : ∀ l b,(∑ a,V l a b)=∑ c,V (l+1) b c) :
    (n : ℝ)*variance Finset.univ u/128≤
      repairedProfileEnergy (oppositeGoodSet G j ε) j u V F := by
  classical
  let B := oppositeGoodSet G j ε
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have hbad := localMinimum_goodSet_card hn G h α j m u hθ ε hε (by linarith only [hsmall]) hu
  have hc : ((outside B).card : ℝ)+(B.card : ℝ)=(n : ℝ) := by exact_mod_cast outside_card_add B
  have heps := mul_le_mul_of_nonneg_right hsmall hnR.le
  have hBpos : (0 : ℝ)<B.card := by nlinarith only [hbad,hc,heps,hnR]
  have hB : 0<B.card := by exact_mod_cast hBpos
  have hFp : 0<F := lt_of_lt_of_le (by positivity : (0 : ℝ)<(n : ℝ)^2/1024) hF
  have hm := physical_repaired_weighted_means_close hn G h α j m u hθ ε hε.le
    (by linarith only [hsmall]) hu V hV hretain hbalance
  have hE : 0≤960160*ε*(n : ℝ)*(∑ a,|u a|) := by positivity
  have hprof := retained_profile_energy_lower B hB j u V F ((n : ℝ)/64)
    (960160*ε*(n : ℝ)*(∑ a,|u a|)) hFp (by positivity) hE hs hdegree (fun l => hm l 0)
  have hv := localMinimum_goodSet_centered_energy hn G h α j m u hθ ε hε
    (by linarith only [hsmall]) hu hzero
  have hvm := mul_le_mul_of_nonneg_left hv (show (0 : ℝ)≤(n : ℝ)/64 by positivity)
  have hnorm := abs_sum_sq_le_variance (Finset.univ : Finset (Fin n)) u
  apply finite_profile_error_absorption (n : ℝ) (variance Finset.univ u) (∑ a,|u a|) F ε
    (repairedProfileEnergy B j u V F) hnR
    (Finset.sum_nonneg (fun a _ => sq_nonneg (u a))) hnorm hε.le hsmall hF
  nlinarith only [hprof,hvm]

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.physical_repaired_profile_energy_lower
