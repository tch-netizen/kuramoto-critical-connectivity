import S7Algebra

namespace KuramotoCore.S7Explicit

/-- A scalar polynomial sublevel cut on an explicit bounded interval. -/
def rootCut : Set ℝ := {q | 0≤q ∧ q≤1 ∧ S7Algebra.polynomial q≤0}

noncomputable def canonicalQ : ℝ := sSup rootCut

noncomputable def mu0 : ℝ := S7Algebra.candidateValue canonicalQ

theorem canonicalQ_eq {q : ℝ} (hq : 0<q) (hq1 : q<1) (hz : S7Algebra.polynomial q=0) :
    canonicalQ=q := by
  have hmem : q∈rootCut := ⟨hq.le,hq1.le,hz.le⟩
  have hupper : ∀ r∈rootCut, r≤q := by
    intro r hr
    by_contra hn
    have hqr : q<r := lt_of_not_ge hn
    have hp := S7Algebra.scaled_polynomial_strict hq hqr
    rw [hz,mul_zero,sub_zero] at hp
    have hPr : 0<S7Algebra.polynomial r :=
      (mul_pos_iff_of_pos_left (sq_pos_of_pos hq)).mp hp
    exact (not_lt_of_ge hr.2.2) hPr
  have hbounded : BddAbove rootCut := ⟨q,hupper⟩
  exact le_antisymm (csSup_le ⟨q,hmem⟩ hupper) (le_csSup hbounded hmem)

theorem canonicalQ_spec : 0<canonicalQ ∧ canonicalQ<1 ∧ S7Algebra.polynomial canonicalQ=0 := by
  obtain ⟨q,hq,_⟩ := S7Algebra.exists_unique_root
  rw [canonicalQ_eq hq.1 hq.2.1 hq.2.2]
  exact hq

theorem mu0_eq_of_root {q : ℝ} (hq : 0<q) (hq1 : q<1) (hz : S7Algebra.polynomial q=0) :
    mu0=(4+2*q)/(7+q) := by
  unfold mu0
  rw [canonicalQ_eq hq hq1 hz]
  rfl

theorem mu0_bounds : (6929077063/10000000000:ℝ)<mu0 ∧
    mu0<(6929077064/10000000000:ℝ) :=
  S7Algebra.candidateValue_bounds canonicalQ_spec.1 canonicalQ_spec.2.2

end KuramotoCore.S7Explicit

#print axioms KuramotoCore.S7Explicit.canonicalQ_spec
#print axioms KuramotoCore.S7Explicit.mu0_bounds
