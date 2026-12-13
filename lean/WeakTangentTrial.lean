import TangentCapacity
import WeakTangentPhysicalDefs
import MixedStrayProfile
import MixedStraySetup

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.WeakTangent
open Round12.TinyTrial Round12.PhysicalDual Round12.WeakStray

theorem raw_trial_cap {n : ℕ} (B : Finset (Fin n)) (j : Fin n→Fin 4)
    (M : ℝ) (hM : 0<M) (hnB : (B.card:ℝ)=(3+d)*M)
    (hshift : shift (masses M B j)≤1/10^30) (i : Fin 4) :
    ((group B j i).card:ℝ)≤(262/1000)*(n:ℝ) := by
  have hh := (abs_le.mp ((delta_bound (masses M B j) i).trans hshift)).2
  have hu : mStar i≤1 := by
    unfold mStar
    split
    · change d≤1
      linarith only [d_box.2]
    · exact le_rfl
  unfold delta at hh
  have hx : masses M B j i≤(262/1000)*(3+d) := by
    linarith only [hh,hu,d_box.1]
  have hcard : (B.card:ℝ)≤n := by
    exact_mod_cast (show B.card≤n by simpa using Finset.card_le_univ B)
  have h1 := (div_le_iff₀ hM).mp hx
  rw [mul_assoc,← hnB] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hcard (by norm_num))

theorem raw_trial_degree {n : ℕ} (G : Graph n) [DecidableRel G.Adj] (B : Finset (Fin n))
    (hdegree : ∀i,S7Explicit.mu0*(n:ℝ)≤(G.degree i:ℝ)+1)
    (hβ : ((outside B).card:ℝ)≤weakShiftRadius^2*(n:ℝ)/100) (i : Fin n) :
    (6929/10000)*(n:ℝ)+((outside B).card:ℝ)≤(G.degree i:ℝ)+1 := by
  have h1 := pow_le_pow_left₀ weakShiftRadius_pos.le weakShiftRadius_tiny 2
  have hu : weakShiftRadius^2/100+6929/10000≤S7Explicit.mu0 := by
    linarith only [h1,S7Explicit.mu0_bounds.1]
  linarith only [hβ,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg n),hdegree i]

theorem raw_trial_rescale (n M β s X Y : ℝ)
    (hM : 0<M) (hn : 3*M≤n) (hb : 0≤β)
    (hth : ((1/800000)*s^2/2048)*n*β≤(A/2)*X+(1/2)*Y) :
    (1/800000)*s^2*(β/M)/400≤(A*X+Y)/M^2 := by
  have he : ((1/800000)*s^2*(β/M)/400)*M^2=(1/800000)*s^2*β*M/400 := by
    field_simp
    ring
  apply (le_div_iff₀ (sq_pos_of_pos hM)).mpr
  rw [he]
  have hs : 0≤s^2*β := by positivity
  linarith only [hth,mul_le_mul_of_nonneg_left hn hs,mul_nonneg hs hM.le]

theorem raw_trial_lower {n : ℕ} (hn : 0<n) (G : Graph n) [DecidableRel G.Adj]
    {θ : Phase n} (h : IsLocalMinimum G θ)
    (B : Finset (Fin n)) (α : ℝ) (j : Fin n→Fin 4) (m : Fin n→ℤ) (t : Phase n)
    (hθ : ∀ i,θ i=α+QuarterSupport.angle (j i)+t i+(2*Real.pi)*(m i : ℝ))
    (M : ℝ) (hM : 0<M) (hnB : (B.card:ℝ)=(3+d)*M)
    (hshift : shift (masses M B j)≤1/10^30)
    (hdegree : ∀i,S7Explicit.mu0*(n:ℝ)≤(G.degree i:ℝ)+1)
    (ht : ∀ i∈B,|t i|≤weakShiftRadius/4)
    (hβ : ((outside B).card:ℝ)≤weakShiftRadius^2*(n:ℝ)/100)
    (htorque : ((∑ i∈B,|t i|)+((outside B).card:ℝ))/(n:ℝ)≤
      (1/800000)*(weakFar weakShiftRadius)^3/10000000)
    (hfar : ∀ e∈outside B,weakFar weakShiftRadius≤Real.cos (θ e-α)^2 ∧
      weakFar weakShiftRadius≤Real.sin (θ e-α)^2) :
    (1/800000)*(weakFar weakShiftRadius)^2*externalMass M B/400 ≤
      (A*restrictedQuadratic G θ B (fun i=>trialC (j i) (t i))+
       restrictedQuadratic G θ B (fun i=>trialS (j i) (t i)))/M^2 := by
  let f : Phase n := fun i=>trialC (j i) (t i)
  let g : Phase n := fun i=>trialS (j i) (t i)
  have hc := raw_trial_cap B j M hM hnB hshift
  have hd := raw_trial_degree G B hdegree hβ
  have hs := weakFar_pos weakShiftRadius_pos
  have hs1 := weakFar_le_one weakShiftRadius_pos (by linarith only [weakShiftRadius_tiny])
  have hcard : (B.card:ℝ)≤n := by
    exact_mod_cast (show B.card≤n by simpa using Finset.card_le_univ B)
  have hnM : 3*M≤(n:ℝ) := by linarith only [hnB,hcard,mul_pos d_pos hM]
  apply raw_trial_rescale (n:ℝ) M _ _ _ _ hM hnM (Nat.cast_nonneg _)
  by_cases hB : (outside B).Nonempty
  · have hcos (i : Fin n) : |f i-QuarterSupport.quarterCos (j i)|≤3* |t i| := by
      simp only [f,trialC,add_sub_cancel_left,abs_mul]
      exact mul_le_mul_of_nonneg_right (kCos_bound _) (abs_nonneg _)
    have hsin (i : Fin n) : |g i-QuarterSupport.quarterSin (j i)|≤3* |t i| := by
      simp only [g,trialS,add_sub_cancel_left,abs_mul]
      exact mul_le_mul_of_nonneg_right (kSin_bound _) (abs_nonneg _)
    apply localMinimum_mixed_compatible_far_strays hn G h α B hB j m t hθ
      (6929/10000) (262/1000) (262/1000) (A/2) (1/2) (1/800000)
      (weakFar weakShiftRadius) (by norm_num) (by norm_num) (by norm_num)
      (hc 0) (hc 2) (hc 1) (hc 3) (by norm_num) hd
      (by constructor <;> linarith only [A_box.1,A_box.2]) (by norm_num)
      (by norm_num) (by norm_num) hs hs1 htorque
      (by linarith only [A_box.2]) (by linarith only [A_box.1]) hfar f g
    · intro i hi
      linarith only [hcos i,ht i hi,weakShiftRadius_tiny]
    · intro i hi
      linarith only [hsin i,ht i hi,weakShiftRadius_tiny]
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _=>(hcos i).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _=>(hsin i).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
  · have hz : (outside B).card=0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hB)
    have hf := localMinimum_restricted_quadratic G h B f
    have hg := localMinimum_restricted_quadratic G h B g
    simp only [hz,Nat.cast_zero,neg_zero,mul_zero,zero_mul] at hf hg ⊢
    exact add_nonneg (mul_nonneg (by have := A_pos; positivity) hf)
      (mul_nonneg (by norm_num) hg)

end KuramotoCore.QuarterKernel.WeakTangent

#print axioms KuramotoCore.QuarterKernel.WeakTangent.raw_trial_lower
