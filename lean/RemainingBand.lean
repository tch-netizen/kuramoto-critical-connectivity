import AbsoluteQuarterRoot
import QuarticFourth60
import QuadrupoleCap
import ClosedCriticalDensity

namespace KuramotoCore.Round12
open QuarterKernel QuarterKernel.WeakTangent WeakStray

/-- A physical witness in the remaining open band. In particular this
    definition retains the local-minimum condition at a degenerate point. -/
def BandWitness {n : ℕ} (G : Graph n) (θ : Phase n) : Prop :=
  S7Explicit.mu0*(n:ℝ)<(minimumDegree G:ℝ)+1 ∧
  IsLocalMinimum G θ ∧ ¬Synchronous θ ∧
  Real.sqrt (orderNormSq θ)<23/200*(n:ℝ) ∧
  secondNorm θ≤(3-4*S7Explicit.mu0)*(n:ℝ) ∧
  3/5*(n:ℝ)<Real.sqrt (orderNormSq (fun i=>4*θ i)) ∧
  Real.sqrt (orderNormSq (fun i=>4*θ i))<(1-weakDeficit weakShiftRadius)*(n:ℝ)

theorem bandWitness_of_closed_degree {n : ℕ} (hn : 0<n) (G : Graph n) {θ : Phase n}
    (hd : S7Explicit.mu0*(n:ℝ)≤(minimumDegree G:ℝ)+1)
    (hl : IsLocalMinimum G θ) (hns : ¬Synchronous θ) : BandWitness G θ := by
  classical
  have h0 := S7Explicit.mu0_bounds.1
  have hd' : (6929/10000:ℝ)*(n:ℝ)≤(minimumDegree G:ℝ)+1 :=
    (mul_le_mul_of_nonneg_right (by linarith only [h0] : (6929/10000:ℝ)≤S7Explicit.mu0)
      (Nat.cast_nonneg n)).trans hd
  refine ⟨lt_of_le_of_ne hd (closed_density_ne_mu0 hn G),hl,hns,
    Transport.localMinimum_first_cap hn G hd' hl hns,
    Quadrupole.localMinimum_second_cap hn G hl hns _ (by linarith only [h0]) hd,
    Quartic.closed_fourth_lower hn G hl hns hd',?_⟩
  by_contra! hu
  apply hns
  apply absolute_quarter_root_sync hn G hl
  · intro i
    have hm : (minimumDegree G:ℝ)≤(G.degree i:ℝ) := by
      exact_mod_cast (show minimumDegree G ≤ G.degree i from G.minDegree_le_degree i)
    exact hd.trans (add_le_add hm le_rfl)
  · linarith only [hu]

theorem critical_eq_mu0_iff_band_empty :
    criticalConnectivity=S7Explicit.mu0 ↔
      ∀n : ℕ, 2≤n → ∀G : Graph n, ∀θ : Phase n, ¬ BandWitness G θ := by
  rw [closed_endpoint_iff]
  constructor
  · exact fun H n hn G θ hw => hw.2.2.1 (H n hn G hw.1 θ hw.2.1)
  · intro H n hn G hd θ hl
    by_contra hns
    exact H n hn G θ (bandWitness_of_closed_degree (by omega) G hd.le hl hns)

end KuramotoCore.Round12

#print axioms KuramotoCore.Round12.bandWitness_of_closed_degree
#print axioms KuramotoCore.Round12.critical_eq_mu0_iff_band_empty
