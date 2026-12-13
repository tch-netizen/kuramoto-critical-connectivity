import TangentPair

open scoped BigOperators
noncomputable section
namespace KuramotoCore.QuarterKernel.WeakTangent
open Round12.TinyTrial Round12.Projective

variable {n : ℕ}

def pairValue (G : Graph n) (θ : Phase n) (X : Fin 4→ℝ) (j : Fin n→Fin 4) (t : Phase n)
    (i v : Fin n) : ℝ :=
  closedEdge G i v*(Real.cos (θ i-θ v)*jumpSq (j i) (j v) (t i) (t v)+
    Real.sin (θ i-θ v)*(mult X (j i) (t i)-mult X (j v) (t v)))

def tangentValue (M : ℝ) (G : Graph n) (θ : Phase n) (B : Finset (Fin n))
    (j : Fin n→Fin 4) (t : Phase n) : ℝ :=
  av M B (fun i=>av M B (pairValue G θ (masses M B j) j t i))/2

theorem pairValue_symm (G : Graph n) (θ : Phase n) (X : Fin 4→ℝ)
    (j : Fin n→Fin 4) (t : Phase n) (i v : Fin n) :
    pairValue G θ X j t i v=pairValue G θ X j t v i := by
  unfold pairValue jumpSq
  rw [closedEdge_symm G v i,← neg_sub (θ i) (θ v),Real.cos_neg,Real.sin_neg]
  ring

theorem tangentValue_eq (M : ℝ) (G : Graph n) (θ : Phase n) (B : Finset (Fin n))
    (j : Fin n→Fin 4) (t : Phase n) :
    let F := pairValue G θ (masses M B j) j t
    tangentValue M G θ B j t=
      ∑p,(pairAv M B j p p F/2+pairAv M B j p (p+1) F+pairAv M B j p (p+2) F/2) :=
  pair_quarter_decomp M B j _ (pairValue_symm G θ (masses M B j) j t)

end KuramotoCore.QuarterKernel.WeakTangent
end

#print axioms KuramotoCore.QuarterKernel.WeakTangent.tangentValue_eq
