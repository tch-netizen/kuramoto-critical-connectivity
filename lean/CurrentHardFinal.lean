import CurrentReduction
import CurrentReduced
import CurrentGram
import CurrentAllPairs
import HullEndpoint6975

noncomputable section
namespace KuramotoCore.Round12.Current
open Real Hull

theorem hard_valid : hard.Valid :=
  valid_of_tests hard (by decide +kernel) hardG_psd hardM_psd hard_degree allHardP allHardK

theorem residual_of_closed {n : ℕ} (hn : 0<n) (G : Graph n)
    (hd : S7Explicit.mu0*(n:ℝ)≤(minimumDegree G:ℝ)+1)
    {θ : Phase n} (h : IsLocalMinimum G θ) (hns : ¬Synchronous θ) :
    ∃D x y z, Residual G D x y z ∧ sqrt (orderNormSq (fun i=>4*θ i))=(1-D)*(n:ℝ) :=
  residual_of_valid hn G hd h hns hard_valid

theorem residual_refined {n : ℕ} (hn : 0<n) (G : Graph n)
    (hd : S7Explicit.mu0*(n:ℝ)≤(minimumDegree G:ℝ)+1)
    {D x y z : ℝ} (hr : Residual G D x y z) : Refined D x y z :=
  hr.2.2.1.refined hn hd (by linarith only [S7Explicit.mu0_bounds.1])
    (by linarith only [S7Explicit.mu0_bounds.2]) hard_valid
    (QuarterKernel.WeakTangent.absolute_quarter_deficit_pos.trans hr.1).le hr.2.1.le hr.2.2.2

theorem critical_eq_mu0_iff_residual_empty :
    criticalConnectivity=S7Explicit.mu0 ↔
      ∀n : ℕ, 2≤n → ∀G : Graph n, S7Explicit.mu0*(n:ℝ)<(minimumDegree G:ℝ)+1 →
        (minimumDegree G:ℝ)+1<6975/10000*(n:ℝ) → ∀D x y z, Refined D x y z → ¬Residual G D x y z := by
  rw [closed_endpoint_iff]
  constructor
  · intro H n hn G hd _ D x y z _ he
    obtain ⟨θ,h,hns⟩ := he.witness
    exact hns (H n hn G hd θ h)
  · intro H n hn G hd θ h
    by_contra hns
    have hu : (minimumDegree G:ℝ)+1<6975/10000*(n:ℝ) :=
      lt_of_not_ge (fun hg=>hns (Arc.sync_closed_6975 (by omega) G hg h))
    obtain ⟨D,x,y,z,he,_⟩ := residual_of_closed (by omega) G hd.le h hns
    exact H n hn G hd hu D x y z (residual_refined (by omega) G hd.le he) he

end KuramotoCore.Round12.Current
end

#print axioms KuramotoCore.Round12.Current.hard_valid
#print axioms KuramotoCore.Round12.Current.residual_of_closed
#print axioms KuramotoCore.Round12.Current.residual_refined
#print axioms KuramotoCore.Round12.Current.critical_eq_mu0_iff_residual_empty
