import TangentPhysical
import WeakTangentPhysicalScalar
import WeakTangentTrial
import WeakMainSoft

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.WeakTangent
open Round12.TinyTrial Round12.PhysicalDual Round12.WeakStray Round12.Projective

variable {n : ℕ}

theorem tangentValue_split (M : ℝ) (G : Graph n) (θ : Phase n)
    (B : Finset (Fin n)) (j : Fin n→Fin 4) (t : Phase n) :
    tangentValue M G θ B j t =
      (A*restrictedQuadratic G θ B (fun i=>trialC (j i) (t i))+
       restrictedQuadratic G θ B (fun i=>trialS (j i) (t i)))/M^2+
      (∑i∈B,mult (masses M B j) (j i) (t i)*restrictedForce G θ B i)/M^2 := by
  let v := fun i=>mult (masses M B j) (j i) (t i)
  let f := fun i=>trialC (j i) (t i)
  let g := fun i=>trialS (j i) (t i)
  have he (i b : Fin n) : pairValue G θ (masses M B j) j t i b=
      A*(closedEdge G i b*Real.cos (θ i-θ b)*(f i-f b)^2)+
      closedEdge G i b*Real.cos (θ i-θ b)*(g i-g b)^2+
      closedEdge G i b*Real.sin (θ i-θ b)*(v i-v b) := by
    dsimp only [pairValue,jumpSq,f,g,v]
    ring
  change tangentValue M G θ B j t =
    (A*restrictedQuadratic G θ B f+restrictedQuadratic G θ B g)/M^2+
    (∑i∈B,v i*restrictedForce G θ B i)/M^2
  rw [← restricted_force_pairing_identity G θ v B]
  simp only [tangentValue,av,← Finset.sum_div,he,restrictedQuadratic,Finset.sum_add_distrib]
  have hsum (F : Fin n→Fin n→ℝ) :
      (∑i∈B,∑b∈B,A*F i b)=A*(∑i∈B,∑b∈B,F i b) := by simp only [Finset.mul_sum]
  rw [hsum (fun i b=>closedEdge G i b*Real.cos (θ i-θ b)*(f i-f b)^2)]
  ring!

theorem tangent_lower_size (B : Finset (Fin n)) (M : ℝ) (hM : 0<M)
    (hnB : (B.card:ℝ)=(3+d)*M)
    (hβ : ((outside B).card:ℝ)≤weakShiftRadius^2*(n:ℝ)/100) :
    (n:ℝ)≤4*M := by
  have hcard : ((outside B).card:ℝ)+(B.card:ℝ)=n := by exact_mod_cast outside_card_add B
  have h1 : weakShiftRadius^2≤1 :=
    (pow_le_pow_left₀ weakShiftRadius_pos.le (by linarith only [weakShiftRadius_tiny] :
      weakShiftRadius≤1) 2).trans (by norm_num)
  linarith only [hcard,hβ,hnB,mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right d_box.2 hM.le,hM]

theorem tangent_lower_torque (N M β s U P : ℝ) (hN : 0<N) (hM : 0<M) (hNM : N≤4*M)
    (hβ : 0≤β) (hs : s≤1)
    (ht : (U+β)/N≤(1/800000)*s^3/10000000) (hp : |P|≤β*(4*U)) :
    -((1/800000)*s^2*(β/M)/2000)≤P/M^2 := by
  have ht' := (div_le_iff₀ hN).mp ht
  have hu : 4*U≤(1/800000)*s^2*M/2000 := by
    have hm := mul_le_mul_of_nonneg_right hs (mul_nonneg (sq_nonneg s) hN.le)
    linarith only [ht',hβ,hm,mul_le_mul_of_nonneg_left hNM (sq_nonneg s),
      mul_nonneg (sq_nonneg s) hM.le]
  apply (le_div_iff₀ (sq_pos_of_pos hM)).mpr
  rw [show -((1/800000)*s^2*(β/M)/2000)*M^2= -((1/800000)*s^2*M/2000)*β by
    field_simp
    ring]
  linarith only [mul_le_mul_of_nonneg_left hu hβ,(abs_le.mp hp).1]

theorem tangent_lower (hn : 0<n) (G : Graph n) [DecidableRel G.Adj]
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
    (1/800000)*(weakFar weakShiftRadius)^2*externalMass M B/500 ≤
      tangentValue M G θ B j t := by
  have htrial := raw_trial_lower hn G h B α j m t hθ M hM hnB hshift hdegree ht hβ htorque hfar
  have hNM := tangent_lower_size B M hM hnB hβ
  have hs := weakFar_le_one weakShiftRadius_pos (by linarith only [weakShiftRadius_tiny])
  let v := fun i=>mult (masses M B j) (j i) (t i)
  have hv : (∑i∈B,|v i|)≤4*(∑i∈B,|t i|) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi=>mult_bound _ hshift (j i) _ _
      (by linarith only [weakShiftRadius_tiny] : weakShiftRadius/4≤1/10^30) (ht i hi))
  have hp := (localMinimum_restricted_force_pairing G h B v).trans
    (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _))
  have hN : (0:ℝ)<n := by exact_mod_cast hn
  have hf := tangent_lower_torque (n:ℝ) M _ _ _ _ hN hM hNM (Nat.cast_nonneg _) hs htorque hp
  rw [tangentValue_split]
  unfold externalMass at htrial ⊢
  dsimp only [v] at hf
  linarith only [htrial,hf]

end KuramotoCore.QuarterKernel.WeakTangent

#print axioms KuramotoCore.QuarterKernel.WeakTangent.tangent_lower
