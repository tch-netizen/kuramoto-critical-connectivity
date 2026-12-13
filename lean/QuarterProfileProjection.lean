import OrdinaryQuarterProfile

open scoped BigOperators

namespace KuramotoCore.QuarterRepair

open Round12.TinyTrial QuarterKernel

theorem profile_pairing_eq_parent {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (u : Phase n)
    (V : (l : Fin 4) → retainedQuarterVertices B j l → retainedQuarterVertices B j (l+1) → ℝ)
    (F : ℝ) (hF : F≠0) (hflow : ∀ l,(∑ a,repairedDegree B j V l a)=F)
    (s r : Fin 4 → ℝ) :
    (∑ a∈B,quarterProfileTest B j u r a*
      softLinearRow (repairedKernel G B j V) j
        (fun b => u b-repairedWeightedMean B j u V (j b)/F) s a)=
      parentLinearPairing (retainedQuarterVertices B j) V
        (fun l a => quarterProfile B j u a.val-
          parentWeightedMean (retainedQuarterVertices B j) (repairedDegree B j V)
            (fun _ b => quarterProfile B j u b.val) l/F)
        (fun _ a => quarterProfile B j u a.val) s r := by
  rw [repaired_kernel_pairing G B j V _ (quarterProfile B j u) (quarterProfileTest B j u r) s r
    (fun a ha => by simp [quarterProfileTest,ha])]
  have he : (fun (l : Fin 4) (a : retainedQuarterVertices B j l) =>
      u a.val-repairedWeightedMean B j u V (j a.val)/F)=
      (fun (l : Fin 4) (a : retainedQuarterVertices B j l) => quarterProfile B j u a.val-
        parentWeightedMean (retainedQuarterVertices B j) (repairedDegree B j V)
          (fun _ b => quarterProfile B j u b.val) l/F) := by
    funext l a
    rw [(Finset.mem_filter.mp a.property).2]
    exact quarterProfile_weighted_representation B j u V F hF hflow l a
  rw [he]

theorem profile_cosine_projection {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (u : Phase n)
    (V : (l : Fin 4) → retainedQuarterVertices B j l → retainedQuarterVertices B j (l+1) → ℝ)
    (F : ℝ) (hF : F≠0) (hflow : ∀ l,(∑ a,repairedDegree B j V l a)=F)
    (hbal : ∀ l b,(∑ a,V l a b)=∑ c,V (l+1) b c) (r : Fin 4 → ℝ) :
    let A := retainedQuarterVertices B j
    let ρ := repairedDegree B j V
    let q := fun (l : Fin 4) (a : A l) => quarterProfile B j u a.val
    (∑ a∈B,quarterProfileTest B j u r a*
      softLinearRow (repairedKernel G B j V) j
        (fun b => u b-repairedWeightedMean B j u V (j b)/F) QuarterSupport.quarterCos a)=
      ∑ l,cosineMoment (parentCorrectedDiag A ρ q F) (parentCorrectedCross A V ρ q F) l*r l := by
  dsimp only
  rw [profile_pairing_eq_parent G B j u V F hF hflow]
  exact parent_cosine_pairing _ V (repairedDegree B j V) _ F r (fun _ _ => rfl) hbal

theorem profile_sine_projection {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (u : Phase n)
    (V : (l : Fin 4) → retainedQuarterVertices B j l → retainedQuarterVertices B j (l+1) → ℝ)
    (F : ℝ) (hF : F≠0) (hflow : ∀ l,(∑ a,repairedDegree B j V l a)=F)
    (hbal : ∀ l b,(∑ a,V l a b)=∑ c,V (l+1) b c) (r : Fin 4 → ℝ) :
    let A := retainedQuarterVertices B j
    let ρ := repairedDegree B j V
    let q := fun (l : Fin 4) (a : A l) => quarterProfile B j u a.val
    (∑ a∈B,quarterProfileTest B j u r a*
      softLinearRow (repairedKernel G B j V) j
        (fun b => u b-repairedWeightedMean B j u V (j b)/F) QuarterSupport.quarterSin a)=
      ∑ l,sineMoment (parentCorrectedDiag A ρ q F) (parentCorrectedCross A V ρ q F) l*r l := by
  dsimp only
  rw [profile_pairing_eq_parent G B j u V F hF hflow]
  exact parent_sine_pairing _ V (repairedDegree B j V) _ F r (fun _ _ => rfl) hbal

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.profile_cosine_projection
#print axioms KuramotoCore.QuarterRepair.profile_sine_projection
