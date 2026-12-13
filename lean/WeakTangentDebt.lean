import WeakTangentDefs

noncomputable section
namespace KuramotoCore.QuarterKernel.WeakTangent

def missingQuadratic (m : Fin 4→ℝ) (i : Fin 4) (x y : ℝ) : ℝ :=
  2*(x-y)*(gR i*x-gL (i+1)*y)+ell m i*x^2-ell m (i+1)*y^2

def missingDebt (i : Fin 4) (x y : ℝ) : ℝ :=
  if i=0 then (x+w*y)^2 else if i=3 then (y+w*x)^2 else x^2+y^2

theorem missingDebt_nonneg (i : Fin 4) (x y : ℝ) : 0≤missingDebt i x y := by
  unfold missingDebt
  split_ifs <;> positivity

end KuramotoCore.QuarterKernel.WeakTangent
end

#print axioms KuramotoCore.QuarterKernel.WeakTangent.missingDebt_nonneg
