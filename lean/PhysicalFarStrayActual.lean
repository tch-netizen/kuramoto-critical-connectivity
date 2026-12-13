import PhysicalFarStrayNumerator

open scoped BigOperators

namespace KuramotoCore.Round12.WeakStray

open TinyTrial PhysicalDual

theorem torque_budget_implies_cost_budget (U β N η s : ℝ)
    (_hU : 0≤U) (hβ : 0≤β) (hN : 0<N) (hη : 0≤η) (hs1 : s≤1)
    (hsmall : (U+β)/N≤η*s^3/10000000) :
    7*U+2*β≤(η*s^2/512)*N/2 := by
  have hss : s^3≤s^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs1) (sq_nonneg s)]
  have hscale := mul_le_mul_of_nonneg_left hss (mul_nonneg hη hN.le)
  have hpos := mul_nonneg (mul_nonneg hη (sq_nonneg s)) hN.le
  have hh := (div_le_iff₀ hN).mp hsmall
  nlinarith only [hβ,hscale,hpos,hh]

/-- A completely physical finite stray estimate. Parent compatibility remains
explicit, while capacities, torque, shared graph edges, denominator positivity,
and the signed main boundary are derived from the actual local minimum. -/
theorem localMinimum_compatible_far_strays {n : ℕ} (hn : 0<n) (G : Graph n)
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
    (hfar : ∀ e∈outside B,s≤Real.cos (θ e-α)^2 ∧ s≤Real.sin (θ e-α)^2) :
    (η*s^2/2048)*(n : ℝ)*((outside B).card : ℝ)≤
      a*restrictedQuadratic G θ B (fun i=>QuarterSupport.quarterCos (j i))+
      b*restrictedQuadratic G θ B (fun i=>QuarterSupport.quarterSin (j i)) := by
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have hcost := torque_budget_implies_cost_budget (∑ i∈B,|t i|) ((outside B).card : ℝ)
    (n : ℝ) η s (Finset.sum_nonneg (fun i _=>abs_nonneg (t i))) (Nat.cast_nonneg _)
    hnR hη.le hs1 hsmall
  have hnum (e : Fin n) (he : e∈outside B) := localMinimum_ideal_far_numerator hn G h α B j m t hθ
    μ E O a b η s hE hO hd h0 h2 h1 h3 hμ hdegree ha hb hη hη1 hs hs1 hsmall
    hfirst hsecond e he (hfar e he).1 (hfar e he).2
  have hh := localMinimum_main_pays_far_strays hn G h α B hB j m t hθ a b (η*s^2/512)
    (by linarith only [ha.1]) (by linarith only [hb.1]) ha.2 hb.2 (by positivity) hnum hcost
  convert hh using 1
  ring

end KuramotoCore.Round12.WeakStray

#print axioms KuramotoCore.Round12.WeakStray.localMinimum_compatible_far_strays
