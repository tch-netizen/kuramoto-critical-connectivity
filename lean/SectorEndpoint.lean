import CurrentHardFinal
import SectorEight
import SectorMixture

noncomputable section
namespace KuramotoCore.Round12.SectorTrial
open Current QuarterKernel QuarterKernel.WeakTangent WeakStray

/-- Separation of the small-deficit argument from the eight closed cells.
    Trials may use the rational lower endpoint of the degree interval. -/
theorem critical_eq_of_sector_trials
    (small : ∀n : ℕ, 2≤n → ∀G : Graph n, S7Explicit.mu0*(n:ℝ)<(minimumDegree G:ℝ)+1 →
      ∀D x y z, D≤5/1000 → Cells D x y z → ¬Residual G D x y z)
    (large : ∀D x y z, 5/1000≤D → D≤1/10 → Eight D x y z →
      ∃m d b : ℕ, Represents m d b (6929/10000) D (boxes x y z)) :
    criticalConnectivity=S7Explicit.mu0 := by
  apply critical_eq_mu0_iff_residual_empty.mpr
  intro n hn G hd _ D x y z hr h
  have hD := absolute_quarter_deficit_pos.trans h.1
  have hc := cells_of_refined hD.le h.2.2.2 hr
  rcases le_total D (5/1000) with hs|hs
  · exact small n hn G hd D x y z hs hc h
  obtain ⟨m,d,b,ht⟩ := large D x y z hs h.2.1.le (eight_of_cells hD.le hc)
  have hm : (6929/10000:ℝ)≤S7Explicit.mu0 := by linarith only [S7Explicit.mu0_bounds.1]
  exact ht.excludes (by omega) G
    ((mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg n)).trans hd.le) hD h.2.2.1.1

end KuramotoCore.Round12.SectorTrial
end

#print axioms KuramotoCore.Round12.SectorTrial.critical_eq_of_sector_trials
