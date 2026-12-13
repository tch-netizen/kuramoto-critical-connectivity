import TangentGeometry
import WeakTangentDebt

open scoped BigOperators
noncomputable section

namespace KuramotoCore.QuarterKernel.WeakTangent
open Round12.TinyTrial Round12.Projective

variable {n : ℕ}

def miss (M : ℝ) (G : Graph n) (B : Finset (Fin n)) (j : Fin n→Fin 4)
    (i : Fin n) (q : Fin 4) : ℝ :=
  av M (group B j q) (fun v=>1-closedEdge G i v)

def missRow (M : ℝ) (G : Graph n) (B : Finset (Fin n)) (j : Fin n→Fin 4)
    (i : Fin n) : ℝ :=
  miss M G B j i (j i+1)+miss M G B j i (j i+3)

def rowSlack (M : ℝ) (G : Graph n) (B : Finset (Fin n)) (j : Fin n→Fin 4)
    (i : Fin n) : ℝ :=
  D (masses M B j) (j i)+externalMass M B+oppRow M G B j i-missRow M G B j i

def slackTerm (M : ℝ) (G : Graph n) (B : Finset (Fin n)) (j : Fin n→Fin 4)
    (t : Phase n) : ℝ :=
  av M B (fun i=>rowSlack M G B j i*(t i)^2)

def debtPair (M : ℝ) (G : Graph n) (B : Finset (Fin n)) (j : Fin n→Fin 4)
    (t : Phase n) (p : Fin 4) : ℝ :=
  av M (group B j p) (fun i=> av M (group B j (p+1))
    (fun v=>(1-closedEdge G i v)*missingDebt p (t i) (t v)))

def loss (M : ℝ) (G : Graph n) (B : Finset (Fin n)) (j : Fin n→Fin 4)
    (t : Phase n) : ℝ :=
  oppMass M G B j + (∑p,(mom M B j t 1 p)^2) + mom M B j t 2 2 +
    slackTerm M G B j t + ∑p,debtPair M G B j t p

end KuramotoCore.QuarterKernel.WeakTangent
end
