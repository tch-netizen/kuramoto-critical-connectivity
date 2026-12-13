import WeakMassPaid
import WeakMassSoft
import MixedStraySetup

open scoped BigOperators
namespace KuramotoCore.Round12.WeakStray
open TinyTrial PhysicalDual QuarterRepair

theorem weak_masked_loss {n : ℕ} (B C : Finset (Fin n)) (t : Phase n) (ε : ℝ)
    (hε : 0<ε) (hε1 : ε≤1) (hCB : C⊆B)
    (hmain : ∀ i∈B,|t i|≤ε/4)
    (hsmall : ((∑ i∈B,|t i|)+((outside B).card:ℝ))/(n:ℝ)≤
      (1/800000)*(weakFar ε)^3/10000000)
    (hpaid : (1/800000)*(weakFar ε)^2*((outside B).card:ℝ)≤16384*variance B t)
    (hcount : ε*((B \ C).card:ℝ)≤32*variance B t)
    (htrim : variance (B \ C) t≤2*ε*variance B t) :
    let u := zeroExtension B t
    let U := Real.sqrt ((n:ℝ)*variance Finset.univ u)
    ((outside B).card:ℝ)≤ε*U ∧
    ε*((outside C).card:ℝ)≤33*ε*U ∧
    variance (outside C) u≤3*ε*variance Finset.univ u ∧
    ((outside B).card:ℝ)*(∑ i∈B,|t i|)≤ε*(n:ℝ)*variance Finset.univ u := by
  let U := Real.sqrt ((n:ℝ)*variance B t)
  have hV : 0≤variance B t := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hU : 0≤U := Real.sqrt_nonneg _
  have hL : (∑ i∈B,|t i|)≤U := by
    apply (sq_le_sq₀ (Finset.sum_nonneg (fun _ _=>abs_nonneg _)) hU).mp
    dsimp [U]
    rw [Real.sq_sqrt (by positivity)]
    exact abs_sum_sq_le_variance B t
  have hVU : variance B t≤ε*U := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hL hε.le)
    unfold variance
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hh := mul_le_mul_of_nonneg_right
      ((hmain i hi).trans (by linarith only [hε] : ε/4≤ε)) (abs_nonneg (t i))
    simpa only [← pow_two,sq_abs] using hh
  obtain ⟨hβ,hbudget⟩ := weak_paid_bounds B t ε hε hsmall hpaid
  have htot : ((B \ C).card:ℝ)+((outside B).card:ℝ)=((outside C).card:ℝ) := by
    have h1 := Finset.card_sdiff_add_card_eq_card hCB
    have h2 := outside_card_add B
    have h3 := outside_card_add C
    exact_mod_cast (show (B \ C).card+(outside B).card=(outside C).card by omega)
  have hc : ε*((outside C).card:ℝ)≤33*ε*U := by
    rw [← htot]
    have hmul := mul_le_mul_of_nonneg_right hε1 (Nat.cast_nonneg (outside B).card : (0:ℝ)≤_)
    nlinarith only [hmul,hβ,hcount,hVU]
  have he : outside C ∩ B=B \ C := by
    ext i
    simp [outside,and_comm]
  dsimp only
  rw [masked_univ_variance,masked_variance,he]
  exact ⟨hβ,hc,by nlinarith only [htrim,mul_nonneg hε.le hV],hbudget⟩

end KuramotoCore.Round12.WeakStray
#print axioms KuramotoCore.Round12.WeakStray.weak_masked_loss
