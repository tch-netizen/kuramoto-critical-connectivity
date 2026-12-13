import WeakMaskedEnergy
import ShiftedMassWitness
import WeakShiftPhysical
import WeakMassSoft
import WeakTrialProfile
import WeightedRootPhysical

open scoped BigOperators
namespace KuramotoCore.QuarterRepair
open Round12.TinyTrial QuarterKernel Round12.PhysicalDual Round12.WeakStray

open RootResponseControl RootStrayCompatibility

/-- At the exact closed-degree endpoint, weak localization forces the retained
masses toward one of three rotations of the critical shape. -/
theorem shifted_ordered_shape {n : ℕ} (hn : 0<n) (G : Graph n)
    [DecidableRel G.Adj] {θ : Phase n} (h : IsLocalMinimum G θ) (hns : ¬Synchronous θ)
    (B : Finset (Fin n)) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (t : Phase n)
    (hθ : ∀ i,θ i=α+QuarterSupport.angle (j i)+t i+(2*Real.pi)*(m i : ℝ))
    (ε : ℝ) (hε : 0<ε) (hsmall : ε≤1/10000000000000000000000)
    (ht : ∀ i∈B,|t i|≤ε/4) (hβ : ((outside B).card:ℝ)≤ε^2*(n:ℝ)/100)
    (hdegree : ∀ i,S7Explicit.mu0*(n : ℝ)≤(G.degree i : ℝ)+1)
    (htorque : ((∑ i∈B,|t i|)+((outside B).card:ℝ))/(n:ℝ)≤
      (1/800000)*(weakFar ε)^3/10000000)
    (hfar : ∀ e∈outside B,weakFar ε≤Real.cos (θ e-α)^2 ∧ weakFar ε≤Real.sin (θ e-α)^2)
    (hmax : ∀ l,(group (weakRetained G B j ε) j l).card≤(group (weakRetained G B j ε) j 0).card)
    (h13 : (group (weakRetained G B j ε) j 3).card≤(group (weakRetained G B j ε) j 1).card)
    (hz : (∑i∈B,t i)=0)
    (τ : ℝ) (hτ : 0≤τ) (hquad : 2*ε≤τ^2/100000000000) (hlinear : 2*ε≤τ/1000000) :
    let R := weakRetained G B j ε
    ((outside R).card:ℝ)≤3*ε*(n:ℝ) ∧
    ∃ s : Fin 3, ∀i, |((group R j i).card : ℝ)/(R.card : ℝ)-RootMassGeometry.massVertices s 2 i|≤
      200*(48004*ε)+Real.sqrt (6000*(2*τ+112*weakShiftBound*(200*(48004*ε)))) := by
  dsimp only
  let R := weakRetained G B j ε
  let u := zeroExtension B t
  let U := Real.sqrt ((n:ℝ)*variance Finset.univ u)
  have hRB : R⊆B := weakRetained_subset G B j ε
  obtain ⟨hbad,hsize,F,V,hF,hV,hflow,hbal,hdeg,hfloor,s,r,hr,hrs,hrep,_,_,hpaid,
    hop,_,hb,hc,htrim,hbudget,hjoint⟩ := shifted_mass_witness hn G h hns B α j m t hθ ε hε
      hsmall ht hβ hdegree htorque hfar hmax h13
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have hp : 0<variance Finset.univ u := by
    dsimp [u]
    rw [masked_univ_variance]
    by_cases hB : (outside B).Nonempty
    · have hcard : (0:ℝ)<(outside B).card := by exact_mod_cast Finset.card_pos.mpr hB
      have hs := weakFar_pos hε
      have ht0 : 0<(1/800000)*(weakFar ε)^2*((outside B).card:ℝ) := by positivity
      linarith only [hpaid,ht0]
    by_contra hnot
    apply hns
    have hpre := dense_degree_preconnected hn G S7Explicit.mu0
      (by linarith only [S7Explicit.mu0_bounds.1]) hdegree
    apply QuarterSupport.synchronous_of_supported_localMinimum G hpre h
    refine ⟨α,j,m,?_⟩
    intro i
    have hi : i∈B := by
      by_contra hmi
      exact hB ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hmi⟩⟩
    have hh : (t i)^2≤variance B t := Finset.single_le_sum (f:=fun a=>(t a)^2)
      (fun _ _=>sq_nonneg _) hi
    have hti : t i=0 := by nlinarith only [hh,le_of_not_gt hnot]
    rw [hθ i,hti,add_zero]
  have hj (a : Fin n) (ha : a∈B) : u a=t a := by simp [u,zeroExtension,ha]
  have hu (a : Fin n) : |u a|≤ε := by
    by_cases ha : a∈B
    · rw [hj a ha]
      exact (ht a ha).trans (by linarith only [hε])
    · simpa [u,zeroExtension,ha] using hε.le
  have hz' : (∑a,u a)=0 := (masked_mass_sum B t).trans hz
  have hU : 0≤U := Real.sqrt_nonneg _
  have hUsq : U^2=(n:ℝ)*variance Finset.univ u := Real.sq_sqrt (by positivity)
  obtain ⟨hm,henergy⟩ := weak_masked_energy hn G h B R α j m t hθ ε hε
    (by linarith only [hsmall]) u hu hj hz' U hU hUsq hb hc hbad htrim hsize F V hF hV hflow hbal hdeg
  have hE : 0<retainedCliqueEnergy R j u := by linarith only [henergy,mul_pos hnR hp]
  have hFp : 0<F := lt_of_lt_of_le (by positivity : (0 : ℝ)<(n : ℝ)^2/1024) hF
  refine ⟨hbad,s,weakShift_physical hn R j u V F (48004*ε) (2*τ) s r hsize hE
    (fun l a b=>⟨(hV l a b).1,(hV l a b).2.1.trans (edge_le_one G a.val b.val)⟩)
    hFp hflow hbal hfloor (by positivity) (by linarith only [hsmall]) hmax hr hrs hrep ?_⟩
  let φ : Phase n := fun i=>α+QuarterSupport.angle (j i)+u i+(2*Real.pi)*(m i : ℝ)
  have he (i : Fin n) (hi : i∈B) : φ i=θ i := by
    dsimp [φ]
    rw [hj i hi,hθ i]
  have hrow := masked_retained_row G B j ε hε.le
  have hV' := masked_retained_bounds G B R hRB j ε hε.le V hV
  have ho : (∑a,fullOppositeRow (mainMask G B) j a)≤16*(n : ℝ)*variance Finset.univ u := by
    rw [mainMask_opposite,masked_univ_variance]
    exact hop
  have hbad' : ((outside R).card:ℝ)≤3*(2*ε)*(n:ℝ) :=
    hbad.trans (mul_le_mul_of_nonneg_right (by linarith only [hε]) hnR.le)
  have htrim' : variance (outside R) u≤3*(2*ε)*variance Finset.univ u :=
    htrim.trans (mul_le_mul_of_nonneg_right (by linarith only [hε]) hp.le)
  refine trimmed_weighted_profile hn (mainMask G B) (θ:=φ) α j m u (fun _=>rfl)
    (2*ε) (by positivity) (by linarith only [hsmall])
    (fun a=>(hu a).trans (by linarith only [hε])) R U hU hUsq.le hbad' htrim'
    ho hrow τ hτ hquad hlinear hsize henergy V hV' F hF hflow hbal hm s r hr hrs ?_ ?_
  · intro f hf
    rw [← mainMask_quadratic G B θ φ _ he]
    have hsoft := weak_mass_soft G h B R hRB α j m t hθ ε hε.le (by linarith only [hsmall])
      (fun a ha=>(ht a ha).trans (by linarith only [hε])) hbad htrim hbudget f hf
    exact hsoft.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hε]) hnR.le) hp.le))
  · intro f g hf hg
    dsimp only [u]
    rw [← mainMask_quadratic G B θ φ _ he,← mainMask_quadratic G B θ φ _ he,
      masked_profile_test B R hRB j t f,masked_profile_test B R hRB j t g]
    exact hjoint f g hf hg

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.shifted_ordered_shape
