import GaugeQuarticTwist
import GaugeQuarticGram

namespace KuramotoCore.Round12.Quartic.Gauge
open Projective

variable {n : ℕ}

def pairTerm (missing : Bool) (u v : Pair) (z : ℤ) : KeyForm :=
  let k := fun e=>key e (u.1-v.1) (u.2.1-v.2.1) u.2.2 (-v.2.2)
  if missing then [(z,k false),(-z,k true)] else [(z,k true)]

def projectTerm (missing s t : Bool) (u v : Pair) (z : ℤ) : KeyForm :=
  pairTerm missing u v z ++ pairTerm missing u (exchange v) (z*signZ s) ++
  pairTerm missing u (reverseSign v) (z*signZ t) ++
  pairTerm missing u (exchange (reverseSign v)) (z*signZ t*signZ s)

noncomputable def pairWeight (G : Graph n) (missing : Bool) : Weight n :=
  if missing then fun x y=>wt G false x y-wt G true x y else wt G true

theorem pairWeight_symm (G : Graph n) (missing : Bool) (x y : Fin n) :
    pairWeight G missing x y=pairWeight G missing y x := by
  cases missing <;> simp [pairWeight,wt_symm G true x y,wt_symm G false x y]

theorem pairWeight_nonneg (G : Graph n) (missing : Bool) (x y : Fin n) :
    0≤pairWeight G missing x y := by
  cases missing
  · exact closedEdge_nonneg G x y
  · exact sub_nonneg.mpr (closedEdge_le_one G x y)

theorem eval_pairTerm (G : Graph n) (θ : Phase n) (missing : Bool)
    (u v : Pair) (z : ℤ) :
    evalKey (value G θ) (pairTerm missing u v z) =
      (z:ℝ)*pairGram (pairWeight G missing) θ u v := by
  cases missing <;> simp only [pairTerm,evalKey_cons,evalKey_nil,value_key,
    pairGram,pairWeight,Bool.false_eq_true,↓reduceIte,angular4_sub,Int.cast_neg] <;> ring

theorem eval_projectTerm (G : Graph n) (θ : Phase n) (missing s t : Bool)
    (u v : Pair) (z : ℤ) :
    evalKey (value G θ) (projectTerm missing s t u v z) =
      (z:ℝ)*projected (pairWeight G missing) θ s t u v := by
  simp only [projectTerm,evalKey_append,eval_pairTerm,projected,twist,Int.cast_mul,signZ_cast]
  ring

theorem project_nonneg (G : Graph n) (θ : Phase n) (missing s t : Bool)
    (l : List (Pair × List ℤ)) :
    0≤evalKey (value G θ) (matrix (projectTerm missing s t) l) :=
  eval_matrix_nonneg (value G θ) _ _ (eval_projectTerm G θ missing s t)
    (projected_positive _ (pairWeight_symm G missing) (pairWeight_nonneg G missing) θ s t) l

end KuramotoCore.Round12.Quartic.Gauge

#print axioms KuramotoCore.Round12.Quartic.Gauge.project_nonneg
