import WeakQuarterCenteredSetup
import PhysicalFarStrayVariance

open scoped BigOperators
namespace KuramotoCore.Round12.WeakStray
open TinyTrial

noncomputable def weakFar (ε : ℝ) : ℝ := (ε/8)^2/8

noncomputable def weakDeficit (ε : ℝ) : ℝ :=
  (cutoffTolerance (ε/8) ((1/800000)/16))^2/2

theorem weakFar_pos {ε : ℝ} (hε : 0<ε) : 0<weakFar ε := by
  unfold weakFar
  positivity

theorem weakFar_le_one {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) : weakFar ε≤1 := by
  unfold weakFar
  nlinarith only [hε,hε1]

theorem weakDeficit_pos {ε : ℝ} (hε : 0<ε) : 0<weakDeficit ε := by
  unfold weakDeficit cutoffTolerance
  positivity

/-- The fourth-harmonic deficit produces the same real lifts and origin
for the main centering, the far directions and the torque estimate. -/
theorem weak_deficit_setup {n : ℕ} (hn : 0<n) (θ : Phase n) (ε : ℝ)
    (hε : 0<ε) (hε1 : ε≤1/10000000000000000000000)
    (hdef : (n : ℝ)-Real.sqrt (orderNormSq (fun i=>4*θ i))≤weakDeficit ε*(n : ℝ)) :
    ∃ α : ℝ,∃ B : Finset (Fin n),∃ j : Fin n→Fin 4,∃ m : Fin n→ℤ,∃ u : Phase n,
      0<B.card ∧
      (∀ i,θ i=α+QuarterSupport.angle (j i)+u i+(2*Real.pi)*(m i : ℝ)) ∧
      (∑ i∈B,u i)=0 ∧
      (∀ i∈B,|u i|≤ε/4) ∧
      ((outside B).card : ℝ)≤ε^2*(n : ℝ)/100 ∧
      ((∑ i∈B,|u i|)+((outside B).card : ℝ))/(n : ℝ)≤(1/800000)*(weakFar ε)^3/10000000 ∧
      (∀ e∈outside B,weakFar ε≤Real.cos (θ e-α)^2 ∧ weakFar ε≤Real.sin (θ e-α)^2) := by
  have hρ : 0<ε/8 := by positivity
  have hρ1 : ε/8≤1 := by linarith only [hε1]
  have ht := cutoffTolerance_bounds (ε/8) ((1/800000)/16) hρ hρ1 (by norm_num) (by norm_num)
  obtain ⟨α,B,j,m,u,hB,hθ,hz,hmain,_hV,_hL,hb,hsmall,hfar⟩ :=
    exists_centered_weak_quarter_setup hn θ (ε/8) (1/800000) hρ hρ1 (by norm_num)
      (by norm_num) (by unfold weakDeficit at hdef;linarith only [hdef])
  refine ⟨α,B,j,m,u,hB,hθ,hz,?_,?_,hsmall,hfar⟩
  · intro i hi
    linarith only [hmain i hi]
  · have hh := mul_le_mul_of_nonneg_right ht.2 (Nat.cast_nonneg n : (0 : ℝ)≤n)
    have hp := mul_nonneg (sq_nonneg ε) (Nat.cast_nonneg n : (0 : ℝ)≤n)
    nlinarith only [hh,hp,hb]

/-- The torque bound supplies one factor of the stray count, and the
signed payment supplies the second. Their product has a full width-square
gain even when the main energy and the stray count both tend to zero. -/
theorem paid_stray_square (b N V η s : ℝ) (hb : 0≤b) (hN : 0≤N) (hV : 0≤V)
    (hη : 0<η) (hs : 0<s) (hsmall : b≤(η*s^3/10000000)*N)
    (hpaid : η*s^2*b≤16384*V) : b^2≤s*N*V := by
  have hh := mul_le_mul_of_nonneg_right hsmall hb
  have hp := mul_le_mul_of_nonneg_right hpaid (mul_nonneg hs.le hN)
  have hp0 : 0≤η*s^2*b*(s*N) := by positivity
  have hnv : 0≤s*N*V := by positivity
  nlinarith only [hh,hp,hp0,hnv]

theorem weak_paid_bounds {n : ℕ} (B : Finset (Fin n)) (u : Phase n) (ε : ℝ)
    (hε : 0<ε)
    (hsmall : ((∑ i∈B,|u i|)+((outside B).card : ℝ))/(n : ℝ)≤
      (1/800000)*(weakFar ε)^3/10000000)
    (hpaid : (1/800000)*(weakFar ε)^2*((outside B).card : ℝ)≤16384*variance B u) :
    ((outside B).card : ℝ)≤ε*Real.sqrt ((n : ℝ)*variance B u) ∧
    ((outside B).card : ℝ)*(∑ i∈B,|u i|)≤ε*(n : ℝ)*variance B u := by
  let b := ((outside B).card : ℝ)
  let V := variance B u
  let U := Real.sqrt ((n : ℝ)*V)
  have hV : 0≤V := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hb : 0≤b := Nat.cast_nonneg _
  have hU : 0≤U := Real.sqrt_nonneg _
  have hnR : (0 : ℝ)≤n := Nat.cast_nonneg _
  have hUsq : U^2=(n : ℝ)*V := Real.sq_sqrt (mul_nonneg hnR hV)
  have hL : 0≤∑ i∈B,|u i| := Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  have hupper : b≤((1/800000)*(weakFar ε)^3/10000000)*(n : ℝ) := by
    rcases hnR.eq_or_lt with hn|hn
    · rw [← hn,mul_zero]
      exact (outside_card_le B).trans hn.ge
    · exact (le_add_of_nonneg_left hL).trans ((div_le_iff₀ hn).mp hsmall)
  have hh := paid_stray_square b (n : ℝ) V (1/800000) (weakFar ε) hb hnR hV
    (by norm_num) (weakFar_pos hε) hupper hpaid
  have hmain : b≤ε*U := by
    apply (sq_le_sq₀ hb (mul_nonneg hε.le hU)).mp
    rw [mul_pow,hUsq]
    have hp : 0≤ε^2*((n : ℝ)*V) := by positivity
    unfold weakFar at hh
    nlinarith only [hh,hp]
  have hsum : (∑ i∈B,|u i|)≤U := by
    apply (sq_le_sq₀ hL hU).mp
    rw [hUsq]
    exact abs_sum_sq_le_variance B u
  refine ⟨hmain,?_⟩
  have hmul := mul_le_mul hmain hsum hL (mul_nonneg hε.le hU)
  change b*(∑ i∈B,|u i|)≤ε*(n : ℝ)*V
  rw [mul_assoc,← hUsq,pow_two,← mul_assoc]
  exact hmul

end KuramotoCore.Round12.WeakStray

#print axioms KuramotoCore.Round12.WeakStray.weakDeficit_pos
#print axioms KuramotoCore.Round12.WeakStray.weak_deficit_setup
#print axioms KuramotoCore.Round12.WeakStray.weak_paid_bounds
