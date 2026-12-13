import QuarterProfileProjection
import QuarterBudgetAbsorption

open scoped BigOperators

namespace KuramotoCore.QuarterRepair

open Round12.TinyTrial QuarterKernel

theorem retainedCliqueEnergy_nonneg {n : ℕ} (B : Finset (Fin n))
    (j : Fin n → Fin 4) (u : Phase n) : 0≤retainedCliqueEnergy B j u := by
  unfold retainedCliqueEnergy
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))))

/-- The two affine response budgets now refer to the exact corrected parent
moments of the actual profile. Every finite transfer error is absorbed explicitly. -/
theorem physical_profile_affine_budgets {n : ℕ} (hn : 0<n) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (u : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+u a+(2*Real.pi)*(m a : ℝ))
    (ε : ℝ) (hε : 0<ε) (hsmall : ε≤1/100000000000000000000) (hu : ∀ a,|u a|≤ε)
    (hsize : ∀ l,(n : ℝ)/16≤((group (oppositeGoodSet G j ε) j l).card : ℝ))
    (henergy : (n : ℝ)*variance Finset.univ u≤2048*retainedCliqueEnergy (oppositeGoodSet G j ε) j u)
    (V : (l : Fin 4) → retainedQuarterVertices (oppositeGoodSet G j ε) j l →
      retainedQuarterVertices (oppositeGoodSet G j ε) j (l+1) → ℝ)
    (hV : ∀ l a b,0≤V l a b ∧ V l a b≤edge G a.val b.val ∧
      (1-48000*ε)*edge G a.val b.val≤V l a b)
    (F : ℝ) (hF : (n : ℝ)^2/1024≤F)
    (hflow : ∀ l,(∑ a,repairedDegree (oppositeGoodSet G j ε) j V l a)=F)
    (hbal : ∀ l b,(∑ a,V l a b)=∑ c,V (l+1) b c)
    (hM : ∀ l k,|repairedWeightedMean (oppositeGoodSet G j ε) j u V l-
      repairedWeightedMean (oppositeGoodSet G j ε) j u V k|≤960160*ε*(n : ℝ)*(∑ a,|u a|)) :
    let B := oppositeGoodSet G j ε
    let A := retainedQuarterVertices B j
    let ρ := repairedDegree B j V
    let q := fun (l : Fin 4) (a : A l) => quarterProfile B j u a.val
    let T := parentSquare A q
    let Z := parentCorrectedDiag A ρ q F
    let C := parentCorrectedCross A V ρ q F
    ∀ r : Fin 4 → ℝ,
      0≤(1001/1000 : ℝ)*retainedCliqueEnergy B j u+2*(∑ l,cosineMoment Z C l*r l)+
        (1001/1000 : ℝ)*(∑ l,((group B j l).card : ℝ)*T l*(r l)^2) ∧
      0≤(1001/1000 : ℝ)*retainedCliqueEnergy B j u+2*(∑ l,sineMoment Z C l*r l)+
        (1001/1000 : ℝ)*(∑ l,((group B j l).card : ℝ)*T l*(r l)^2) := by
  dsimp only
  let B := oppositeGoodSet G j ε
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
  intro r
  let v := quarterProfileTest B j u r
  have hv := quarterProfileTest_centered B j u r hsz
  have htest := centered_clique_energy_lower hn B j v hv.1 hv.2 hsize
  have hE := retainedCliqueEnergy_nonneg B j u
  have hH := retainedCliqueEnergy_nonneg B j v
  have hraw := physical_finite_joint_budget hn G h α j m u hθ ε hε
    (by linarith only [hsmall]) hu hsize henergy v hv.1 hv.2
  have herr (s : Fin 4 → ℝ)
      (hs : ∀ a b d,|d|≤2*ε→
        |(QuarterSupport.pairCos a b*Real.cos d-QuarterSupport.pairSin a b*Real.sin d+
          QuarterSupport.pairSin a b*d)*(s a-s b)|≤
          (if b=a+2 then (2 : ℝ) else 0)+2*ε*|d|)
      (hcoef : ∀ a b,|QuarterSupport.pairSin a b*(s a-s b)|≤1) :
      (physicalCoupling G θ (fun a => s (j a)) v-
        ∑ a∈B,v a*softLinearRow (repairedKernel G B j V) j
          (fun b => u b-repairedWeightedMean B j u V (j b)/F) s a)^2≤
        13107200*ε*retainedCliqueEnergy B j u*retainedCliqueEnergy B j v := by
    have hh := physical_centered_coupling_error hn G h α j m u hθ ε hε hsmall hu
      s hs hcoef V hV (repairedWeightedMean B j u V) F hF hM v hv.1
    have hnv : 0≤(n : ℝ)*variance Finset.univ v :=
      mul_nonneg hnR.le (Finset.sum_nonneg (fun a _ => sq_nonneg _))
    have hp := mul_le_mul henergy htest hnv (mul_nonneg (by norm_num : (0 : ℝ)≤2048) hE)
    have hm := mul_le_mul_of_nonneg_left hp (show 0≤400*ε by positivity)
    nlinarith only [hh,hm]
  have hcos := herr QuarterSupport.quarterCos
    (fun a b d hd => cosine_soft_taylor_error a b d ε hε.le (by linarith only [hsmall]) hd)
    cosine_soft_coefficient_le
  have hsin := herr QuarterSupport.quarterSin
    (fun a b d hd => sine_soft_taylor_error a b d ε hε.le (by linarith only [hsmall]) hd)
    sine_soft_coefficient_le
  have hpc := profile_cosine_projection G B j u V F hFp.ne' hflow hbal r
  have hps := profile_sine_projection G B j u V F hFp.ne' hflow hbal r
  change (∑ a∈B,v a*softLinearRow (repairedKernel G B j V) j
    (fun b => u b-repairedWeightedMean B j u V (j b)/F) QuarterSupport.quarterCos a)=∑ l,cosineMoment Z C l*r l at hpc
  change (∑ a∈B,v a*softLinearRow (repairedKernel G B j V) j
    (fun b => u b-repairedWeightedMean B j u V (j b)/F) QuarterSupport.quarterSin a)=∑ l,sineMoment Z C l*r l at hps
  rw [hpc] at hcos
  rw [hps] at hsin
  have hc := coupling_error_absorb _ _ ε _ _ hE hH hsmall hcos hraw.1
  have hs := coupling_error_absorb _ _ ε _ _ hE hH hsmall hsin hraw.2
  have he := quarterProfileTest_energy B j u r hsz
  change retainedCliqueEnergy B j v=_ at he
  rw [he] at hc hs
  exact ⟨hc,hs⟩

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.physical_profile_affine_budgets
