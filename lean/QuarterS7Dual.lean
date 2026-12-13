import QuarterS7Response

namespace KuramotoCore.QuarterKernel

def fSlope (q w : ℝ) : ℝ := -4*q^2*w-4*q^2+4
def eSlope (q w : ℝ) : ℝ := -2*(q+1)^2*w
def cosineDual (q w : ℝ) : ℝ := fSlope q w-eSlope q w
def sineDual (q w : ℝ) : ℝ := -(fSlope q w+eSlope q w)

theorem dual_square_identity (q v w : ℝ) :
    cosineDual q v*(S7Corner.f q w+S7Corner.e q w)+
      sineDual q v*(S7Corner.f q w-S7Corner.e q w)=
    cosineDual q v*(S7Corner.f q v+S7Corner.e q v)+
      sineDual q v*(S7Corner.f q v-S7Corner.e q v)-
      8*(q+1)^2*(1-q^2)*(w-v)^2 := by
  unfold cosineDual sineDual fSlope eSlope S7Corner.f S7Corner.e
  ring

theorem dual_weights_positive {q w : ℝ}
    (hql : 13/20≤q) (hqu : q≤3253/5000) (hwl : 139/100≤w) (hwu : w≤7/5) :
    0<cosineDual q w ∧ 0<sineDual q w := by
  have hq2l : (169/400:ℝ)≤q^2 := by nlinarith
  have hq2u : q^2≤(53/125:ℝ) := by nlinarith
  have hq2wl := mul_le_mul hq2l hwl (by norm_num : (0:ℝ)≤139/100) (sq_nonneg q)
  have hq2wu := mul_le_mul hq2u hwu (by linarith) (by norm_num : (0:ℝ)≤53/125)
  have hqw : (1807/2000:ℝ)≤q*w := by
    have ht := mul_le_mul hql hwl (by norm_num : (0:ℝ)≤139/100) (by linarith : 0≤q)
    norm_num at ht
    exact ht
  unfold cosineDual sineDual fSlope eSlope
  constructor <;> nlinarith

/-- An exact common dual for the two S7-curve response budgets at their root.
It certifies only that fixed parent curve, not arbitrary quarter parents. -/
theorem root_budget_dual (w : ℝ) :
    cosineDual S7Explicit.canonicalQ (S7Corner.wAt S7Explicit.canonicalQ)*
      s7CosineBudget S7Explicit.canonicalQ w+
    sineDual S7Explicit.canonicalQ (S7Corner.wAt S7Explicit.canonicalQ)*
      s7SineBudget S7Explicit.canonicalQ w=
    -16*(S7Explicit.canonicalQ+1)^2*(1-S7Explicit.canonicalQ^2)*
      (w-S7Corner.wAt S7Explicit.canonicalQ)^2 := by
  obtain ⟨hf,he,_,_⟩ := S7Corner.root_corner S7Explicit.canonicalQ_spec.1 S7Explicit.canonicalQ_spec.2.2
  obtain ⟨hc,hs⟩ := s7_budget_identities S7Explicit.canonicalQ w
  have hd := dual_square_identity S7Explicit.canonicalQ (S7Corner.wAt S7Explicit.canonicalQ) w
  rw [hf,he] at hd
  rw [hc,hs]
  nlinarith only [hd]

theorem root_dual_positive :
    0<cosineDual S7Explicit.canonicalQ (S7Corner.wAt S7Explicit.canonicalQ) ∧
    0<sineDual S7Explicit.canonicalQ (S7Corner.wAt S7Explicit.canonicalQ) := by
  obtain ⟨hql,hqu⟩ := S7Algebra.root_rational_bounds S7Explicit.canonicalQ_spec.1 S7Explicit.canonicalQ_spec.2.2
  obtain ⟨_,_,hwl,hwu⟩ := S7Corner.root_corner S7Explicit.canonicalQ_spec.1 S7Explicit.canonicalQ_spec.2.2
  exact dual_weights_positive (by linarith) (by linarith) hwl.le hwu.le

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.root_budget_dual
#print axioms KuramotoCore.QuarterKernel.root_dual_positive
