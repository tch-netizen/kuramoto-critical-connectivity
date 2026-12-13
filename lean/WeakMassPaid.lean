import WeakMassCapacity
import PhysicalFarStrayVariance

open scoped BigOperators
namespace KuramotoCore.Round12.WeakStray
open TinyTrial PhysicalDual

theorem weak_mass_variance_loss {n : ℕ} (hn : 0<n) (G : Graph n)
    (B : Finset (Fin n)) (j : Fin n → Fin 4) (t : Phase n)
    (ε : ℝ) (hε : 0<ε) (hsmall : ε≤1) (ht : ∀ i∈B,|t i|≤ε/4)
    (hb : ((outside B).card:ℝ)≤ε^2*(n:ℝ)/100)
    (hop : oppositeCount G B j≤16*(n:ℝ)*variance B t) :
    let C := weakRetained G B j ε
    ε*((B \ C).card:ℝ)≤32*variance B t ∧ variance (B \ C) t≤2*ε*variance B t := by
  let C := weakRetained G B j ε
  have hh := weakRetained_count_bound hn G B j ε (16*variance B t) hε hsmall hb
    (by nlinarith only [hop])
  have hc : ε*((B \ C).card:ℝ)≤32*variance B t := by linarith only [hh]
  refine ⟨hc,?_⟩
  have hp : variance (B \ C) t≤(ε/4)^2*((B \ C).card:ℝ) := by
    calc
      _ ≤ ∑ _i∈B \ C,(ε/4)^2 := by
        apply Finset.sum_le_sum
        intro i hi
        simpa using pow_le_pow_left₀ (abs_nonneg _) (ht i (Finset.mem_sdiff.mp hi).1) 2
      _ = _ := by simp [mul_comm]
  nlinarith only [hp,mul_le_mul_of_nonneg_left hc hε.le]

/-- Compatible far-angle cost pays for the stray boundary term before
bounding opposite edges, so the main trim loss has no inverse far-angle factor. -/
theorem weak_mass_paid_trim {n : ℕ} (hn : 0<n) (G : Graph n)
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
    (ε : ℝ) (hε : 0<ε) (hεsmall : ε≤1) (ht : ∀ i∈B,|t i|≤ε/4)
    (hβ : ((outside B).card:ℝ)≤ε^2*(n:ℝ)/100) :
    let C := weakRetained G B j ε
    η*s^2*((outside B).card:ℝ)≤16384*variance B t ∧
    oppositeCount G B j≤16*(n:ℝ)*variance B t ∧
    ε*((B \ C).card:ℝ)≤32*variance B t ∧ variance (B \ C) t≤2*ε*variance B t := by
  have ht' : ∀i∈B,|t i|≤1/4 := fun i hi=>(ht i hi).trans (by linarith only [hεsmall])
  have hvar := localMinimum_far_stray_variance hn G h α B hB j m t hθ μ E O a b η s hE hO hd
    h0 h2 h1 h3 hμ hdegree ha hb hη hη1 hs hs1 hsmall hfirst hsecond hfar
    (1/4) (by norm_num) (by norm_num) ht'
  have hpay := localMinimum_compatible_far_strays hn G h α B hB j m t hθ μ E O a b η s hE hO hd
    h0 h2 h1 h3 hμ hdegree ha hb hη hη1 hs hs1 hsmall hfirst hsecond hfar
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hU : 0≤∑ i∈B,|t i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hβ0 : 0≤((outside B).card:ℝ) := Nat.cast_nonneg _
  have hcost := torque_budget_implies_cost_budget _ _ _ _ _ hU hβ0 hnR hη.le hs1 hsmall
  have hm : 2*(∑ i∈B,|t i|)≤(η*s^2/2048)*(n:ℝ) := by
    nlinarith only [hcost,hβ0,hU]
  have hop := weak_opposite_paid G h B α j m t hθ ht' a b ha hb
    (by nlinarith only [hpay,mul_le_mul_of_nonneg_right hm hβ0])
  exact ⟨hvar,hop,weak_mass_variance_loss hn G B j t ε hε hεsmall ht hβ hop⟩

end KuramotoCore.Round12.WeakStray

#print axioms KuramotoCore.Round12.WeakStray.weak_mass_paid_trim
