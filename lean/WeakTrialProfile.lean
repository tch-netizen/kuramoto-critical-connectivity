import WeakTrialScalar

open scoped BigOperators
namespace KuramotoCore.QuarterRepair
open Round12.TinyTrial QuarterKernel Round12.PhysicalDual Round12.WeakStray

open RootResponseControl RootStrayCompatibility

theorem trimmed_weighted_profile {n : ℕ} (hn : 0<n) (G : Graph n) {θ : Phase n}
    (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (ε : ℝ) (hε : 0<ε) (hsmall : ε≤1/100000000000000000000) (hu : ∀ a,|u a|≤ε)
    (B : Finset (Fin n)) (U : ℝ)
    (hU : 0≤U) (hUsq : U^2≤(n : ℝ)*variance Finset.univ u)
    (hb : ((outside B).card : ℝ)≤3*ε*(n : ℝ))
    (he : variance (outside B) u≤3*ε*variance Finset.univ u)
    (ho : (∑a,fullOppositeRow G j a)≤16*(n : ℝ)*variance Finset.univ u)
    (hrow : ∀a∈B,fullOppositeRow G j a≤ε*(n : ℝ))
    (τ : ℝ) (hτ : 0≤τ) (hquad : ε≤τ^2/100000000000) (hlinear : ε≤τ/1000000)
    (hsize : ∀ l,(n : ℝ)/16≤((group B j l).card : ℝ))
    (henergy : (n : ℝ)*variance Finset.univ u≤2048*retainedCliqueEnergy B j u)
    (V : (l : Fin 4) → retainedQuarterVertices B j l →
      retainedQuarterVertices B j (l+1) → ℝ)
    (hV : ∀ l a b,0≤V l a b ∧ V l a b≤edge G a.val b.val ∧
      (1-48000*ε)*edge G a.val b.val≤V l a b)
    (F : ℝ) (hF : (n : ℝ)^2/1024≤F)
    (hflow : ∀ l,(∑ a,repairedDegree B j V l a)=F)
    (hbal : ∀ l b,(∑ a,V l a b)=∑ c,V (l+1) b c)
    (hM : ∀ l k,|repairedWeightedMean B j u V l-
      repairedWeightedMean B j u V k|≤960160*ε*(n : ℝ)*U)
    (s : Fin 3) (r : Fin 4→ℝ) (hr : ∀v,0≤r v) (hrs : (∑v,r v)=1)
    (hsoft : ∀ f : Fin 4→ℝ, f=QuarterSupport.quarterCos ∨ f=QuarterSupport.quarterSin →
      hessianForm G θ (fun i => f (j i))≤retainedCliqueEnergy B j u+20*ε*(n:ℝ)*variance Finset.univ u)
    (hj : ∀ f g : Fin 4→ℝ,(∀ i,|f i|≤4) → (∀ i,|g i|≤4) →
      0≤cosWeight s r*hessianForm G θ (fun i => QuarterSupport.quarterCos (j i)+quarterProfileTest B j u f i)+
      sinWeight s r*hessianForm G θ (fun i => QuarterSupport.quarterSin (j i)+quarterProfileTest B j u g i)) :
    let A := retainedQuarterVertices B j
    let ρ := repairedDegree B j V
    let q := fun (l : Fin 4) (a : A l) => quarterProfile B j u a.val
    let T := parentSquare A q
    let Z := parentCorrectedDiag A ρ q F
    let C := parentCorrectedCross A V ρ q F
    let S := fun i => ((group B j i).card : ℝ)
    let E := retainedCliqueEnergy B j u
    (-(2*τ))*E≤responsePair (cosResponse s r) S T (cosineMoment Z C) E+
      responsePair (sinResponse s r) S T (sineMoment Z C) E := by
  dsimp only
  let A := retainedQuarterVertices B j
  let ρ := repairedDegree B j V
  let q := fun (l : Fin 4) (a : A l) => quarterProfile B j u a.val
  let Z := parentCorrectedDiag A ρ q F
  let C := parentCorrectedCross A V ρ q F
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have hFp : 0<F := lt_of_lt_of_le (by positivity : (0 : ℝ)<(n : ℝ)^2/1024) hF
  have hsz : ∀ l,0<(group B j l).card := by
    intro l
    exact_mod_cast (lt_of_lt_of_le (by positivity : (0 : ℝ)<(n : ℝ)/16) (hsize l))
  let S := fun i => ((group B j i).card : ℝ)
  let T := parentSquare A q
  let E := retainedCliqueEnergy B j u
  have hE := retainedCliqueEnergy_nonneg B j u
  have hST (i : Fin 4) : 0≤S i*T i :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have htest (p d W : Fin 4→ℝ) (hp : ∀i,|p i|≤4)
      (hd : d=QuarterSupport.quarterCos ∨ d=QuarterSupport.quarterSin)
      (hs : ∀ a b x,|x|≤2*ε→
        |(QuarterSupport.pairCos a b*Real.cos x-QuarterSupport.pairSin a b*Real.sin x+
          QuarterSupport.pairSin a b*x)*(d a-d b)|≤
          (if b=a+2 then (2 : ℝ) else 0)+2*ε*|x|)
      (hcoef : ∀ a b,|QuarterSupport.pairSin a b*(d a-d b)|≤1)
      (hproj : (∑ a∈B,quarterProfileTest B j u p a*softLinearRow (repairedKernel G B j V) j
        (fun b => u b-repairedWeightedMean B j u V (j b)/F) d a)=∑ l,W l*p l) :
      hessianForm G θ (fun i => d (j i)+quarterProfileTest B j u p i)≤trialValue S T W p E+τ*E := by
    let v := quarterProfileTest B j u p
    have hv := quarterProfileTest_centered B j u p hsz
    have hvE := centered_clique_energy_lower hn B j v hv.1 hv.2 hsize
    have hrv := trimmed_hard_budget hn G B α j m u hθ ε hε hb hu v hv.1
    have hdiff := trimmed_centered_coupling_error hn G α j m u hθ ε hε hsmall hu
      B U hU hUsq hb he ho hrow d hs hcoef V hV (repairedWeightedMean B j u V) F hF hM
      (quarterProfileTest B j u p) hv.1
    rw [hproj] at hdiff
    have hdiff' : (physicalCoupling G θ (fun a=>d (j a)) v-∑ l,W l*p l)^2≤
        1000*ε*((n:ℝ)*variance Finset.univ u)*((n:ℝ)*variance Finset.univ v) := by
      convert hdiff using 1
      ring
    have hv0 : 0≤(n:ℝ)*variance Finset.univ v :=
      mul_nonneg hnR.le (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hsoft' := hsoft d hd
    have hs' : hessianForm G θ (fun i => d (j i))≤E+20*ε*((n:ℝ)*variance Finset.univ u) := by
      linarith only [hsoft']
    have hv' : hessianForm G θ v≤retainedCliqueEnergy B j v+8*ε*((n:ℝ)*variance Finset.univ v) := by
      linarith only [hrv]
    have hl := bounded_profile_transfer _ _ _ _ _ _ _ _ ε τ hE hv0 hε.le hτ hquad hlinear henergy hvE
      (bounded_profile_energy B j u hsz p hp) hs' hv' hdiff'
    have hvId : retainedCliqueEnergy B j v=∑l,S l*T l*(p l)^2 :=
      quarterProfileTest_energy B j u p hsz
    rw [hvId] at hl
    rw [← hessian_polarization] at hl
    exact hl
  apply weighted_trial_transfer s r S T Z C E (2*τ) hr hrs hST
  intro f g hf hg
  have hw := weight_bounds s r hr hrs
  apply weighted_profile_transfer _ _ _ _ _ _ τ E hw.1 hw.2 hτ hE (hj f g hf hg)
  · exact htest f QuarterSupport.quarterCos (cosineMoment Z C) hf (.inl rfl)
      (fun a b x hx => cosine_soft_taylor_error a b x ε hε.le (by linarith only [hsmall]) hx)
      cosine_soft_coefficient_le (profile_cosine_projection G B j u V F hFp.ne' hflow hbal f)
  · exact htest g QuarterSupport.quarterSin (sineMoment Z C) hg (.inr rfl)
      (fun a b x hx => sine_soft_taylor_error a b x ε hε.le (by linarith only [hsmall]) hx)
      sine_soft_coefficient_le (profile_sine_projection G B j u V F hFp.ne' hflow hbal g)

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.trimmed_weighted_profile
