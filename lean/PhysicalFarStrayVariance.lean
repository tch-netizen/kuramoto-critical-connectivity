import WeakStrayVariance
import PhysicalFarStrayActual

open scoped BigOperators
namespace KuramotoCore.Round12.WeakStray
open TinyTrial PhysicalDual

/-- Actual compatible far vertices are bounded by the main phase variance;
no vanishing stray-to-variance ratio is postulated. -/
theorem localMinimum_far_stray_variance {n : ℕ} (hn : 0<n) (G : Graph n)
    [DecidableRel G.Adj] {θ : Phase n} (h : IsLocalMinimum G θ) (α : ℝ)
    (B : Finset (Fin n)) (hB : (outside B).Nonempty)
    (j : Fin n→Fin 4) (m : Fin n→ℤ) (t : Phase n)
    (hθ : ∀ i,θ i=α+QuarterSupport.angle (j i)+t i+(2*Real.pi)*(m i : ℝ))
    (μ E O a b η s : ℝ) (hE : 0<E) (hO : 0<O) (hd : 0<μ-E-O)
    (h0 : ((group B j 0).card : ℝ)≤E*(n : ℝ))
    (h2 : ((group B j 2).card : ℝ)≤E*(n : ℝ))
    (h1 : ((group B j 1).card : ℝ)≤O*(n : ℝ))
    (h3 : ((group B j 3).card : ℝ)≤O*(n : ℝ))
    (hμ : 1/2≤μ) (hdegree : ∀ e,μ*(n : ℝ)+((outside B).card : ℝ)≤(G.degree e : ℝ)+1)
    (ha : 1/4≤a ∧ a≤1) (hb : 1/4≤b ∧ b≤1)
    (hη : 0<η) (hη1 : η≤1) (hs : 0<s) (hs1 : s≤1)
    (hsmall : ((∑ i∈B,|t i|)+((outside B).card : ℝ))/(n : ℝ)≤η*s^3/10000000)
    (hfirst : (a+b+η)*E^2≤4*b*O*(μ-E-O))
    (hsecond : (a+b+η)*O^2≤4*a*E*(μ-E-O))
    (hfar : ∀ e∈outside B,s≤Real.cos (θ e-α)^2 ∧ s≤Real.sin (θ e-α)^2)
    (ε : ℝ) (hε : 0≤ε) (hεsmall : ε≤1/2) (ht : ∀ i∈B,|t i|≤ε) :
    η*s^2*((outside B).card : ℝ)≤16384*variance B t := by
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have hpay := localMinimum_compatible_far_strays hn G h α B hB j m t hθ
    μ E O a b η s hE hO hd h0 h2 h1 h3 hμ hdegree ha hb hη hη1 hs hs1 hsmall hfirst hsecond hfar
  have hMpay : (η*s^2/512)*(n : ℝ)*((outside B).card : ℝ)/4≤
      a*restrictedQuadratic G θ B (fun i=>QuarterSupport.quarterCos (j i))+
      b*restrictedQuadratic G θ B (fun i=>QuarterSupport.quarterSin (j i)) := by
    convert hpay using 1
    ring
  have hmean : (∑ i∈B,|t i|)≤(η*s^2/512)*(n : ℝ)/16 := by
    have hh := (div_le_iff₀ hnR).mp hsmall
    have hss : s^3≤s^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hs1) (sq_nonneg s)]
    have hm := mul_le_mul_of_nonneg_left hss (mul_nonneg hη.le hnR.le)
    have hp : 0≤η*s^2*(n : ℝ) := by positivity
    have hbc : (0 : ℝ)≤(outside B).card := Nat.cast_nonneg _
    nlinarith only [hh,hm,hp,hbc]
  have hh := localMinimum_stray_variance_control hn G h B α j m t (fun i _=>hθ i)
    ε (η*s^2/512) a b hε hεsmall ht
    ⟨by linarith only [ha.1],ha.2⟩ ⟨by linarith only [hb.1],hb.2⟩ hmean hMpay
  linarith only [hh]

end KuramotoCore.Round12.WeakStray
#print axioms KuramotoCore.Round12.WeakStray.localMinimum_far_stray_variance
