import QuarterParentMass

namespace KuramotoCore.QuarterKernel

private theorem six_soft_mode_budget_any (μ P : ℝ) (K L : ℕ)
    (hμ : (6929/10000 : ℝ) ≤ μ)
    (hPlo : 2*μ-1 ≤ P) (hPhi : P ≤ 2-2*μ)
    (hbudgetK : (K : ℝ)*(P+μ-1)*(199/200)^2 ≤ P)
    (hbudgetL : (L : ℝ)*(μ-P)*(199/200)^2 ≤ 1-P) : K+L ≤ 6 := by
  have hbaseK : 0 ≤ P+μ-1 := by linarith only [hμ,hPlo]
  have hbaseL : 0 ≤ μ-P := by linarith only [hμ,hPhi]
  have hk : ((max K 2 : ℕ) : ℝ)*(P+μ-1)*(199/200)^2 ≤ P := by
    by_cases h : 2 ≤ K
    · rw [max_eq_left h]
      exact hbudgetK
    · rw [max_eq_right (by omega : K ≤ 2)]
      norm_num
      nlinarith only [hbaseK,hPhi]
  have hl : ((max L 2 : ℕ) : ℝ)*(μ-P)*(199/200)^2 ≤ 1-P := by
    by_cases h : 2 ≤ L
    · rw [max_eq_left h]
      exact hbudgetL
    · rw [max_eq_right (by omega : L ≤ 2)]
      norm_num
      nlinarith only [hbaseL,hPlo]
  have hh := six_soft_mode_budget μ P (max K 2) (max L 2) hμ hPlo hPhi
    (Nat.le_max_right _ _) (Nat.le_max_right _ _) hk hl
  have hK := Nat.le_max_left K 2
  have hL := Nat.le_max_left L 2
  omega

/-- An exact quarter parent of closed density at least.6929 has at most six
orthonormal normalized-adjacency modes with eigenvalue at least199/200 across
its two opposite-pair internal graphs. This is a physical finite-graph theorem;
it is not a finite phase-support theorem or a global localization theorem. -/
theorem physical_quarter_six_high_modes {n K L : ℕ} (hn : 0 < n)
    (G : Graph n) [DecidableRel G.Adj] (θ : Phase n) (label : Fin n → Fin 4) (μ : ℝ)
    (hμ : (6929/10000 : ℝ) ≤ μ)
    (hcos : ∀ i j, Real.cos (θ i-θ j)=QuarterSupport.pairCos (label i) (label j))
    (hPSD : ∀ v, 0 ≤ hessianForm G θ v) (hsurj : Function.Surjective label)
    (hdegree : ∀ i, μ*(n : ℝ) ≤ (G.degree i : ℝ)+1)
    (v : Fin K → EuclideanSpace ℝ (Fin n)) (ev : Fin K → ℝ)
    (w : Fin L → EuclideanSpace ℝ (Fin n)) (ew : Fin L → ℝ)
    (hv : Orthonormal ℝ v) (hw : Orthonormal ℝ w)
    (hEV : ∀ a, (199/200 : ℝ) ≤ ev a) (hEW : ∀ a, (199/200 : ℝ) ≤ ew a)
    (heigenV : ∀ a i, (∑ j, restrictedNormalized (evenSet label) (closedEdge G)
      (internalClosedDegree G (evenSet label)) i j*v a j)=ev a*v a i)
    (heigenW : ∀ a i, (∑ j, restrictedNormalized (Round12.TinyTrial.outside (evenSet label))
      (closedEdge G) (internalClosedDegree G (Round12.TinyTrial.outside (evenSet label))) i j*w a j)=ew a*w a i) :
    K+L ≤ 6 := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  let S := evenSet label
  let O := Round12.TinyTrial.outside S
  let P := (S.card : ℝ)/(n : ℝ)
  have hmass := opposite_pair_mass_bounds G θ label μ hcos hPSD hsurj hdegree
  change (2*μ-1)*(n : ℝ) ≤ (S.card : ℝ) ∧ (S.card : ℝ) ≤ (2-2*μ)*(n : ℝ) at hmass
  have hP : (S.card : ℝ)=P*(n : ℝ) := by
    dsimp [P]
    rw [div_mul_cancel₀ _ hn0.ne']
  have htotal : (O.card : ℝ)+(S.card : ℝ)=(n : ℝ) := by
    have hh := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    have he : O.card+S.card=n := by simpa [O,Round12.TinyTrial.outside] using hh
    exact_mod_cast he
  have hO : (O.card : ℝ)=(1-P)*(n : ℝ) := by nlinarith only [htotal,hP]
  have hPlo : 2*μ-1 ≤ P := (le_div_iff₀ hn0).mpr hmass.1
  have hPhi : P ≤ 2-2*μ := (div_le_iff₀ hn0).mpr hmass.2
  have hpositive : 0 < (3*μ-2)*(n : ℝ) :=
    mul_pos (by linarith only [hμ]) hn0
  have hdS : 0 < (S.card : ℝ)+(μ-1)*(n : ℝ) := by nlinarith only [hmass.1,hpositive]
  have hdO : 0 < (O.card : ℝ)+(μ-1)*(n : ℝ) := by
    nlinarith only [hmass.2,htotal,hpositive]
  have hK := physical_induced_eigenfamily_budget G S μ (199/200) hdegree hdS
    (by norm_num) v ev hv hEV heigenV
  have hL := physical_induced_eigenfamily_budget G O μ (199/200) hdegree hdO
    (by norm_num) w ew hw hEW heigenW
  apply six_soft_mode_budget_any μ P K L hμ hPlo hPhi
  · apply (mul_le_mul_right hn0).mp
    calc
      _ = (K : ℝ)*(199/200)^2*((S.card : ℝ)+(μ-1)*(n : ℝ)) := by rw [hP]; ring
      _ ≤ (S.card : ℝ) := hK
      _ = P*(n : ℝ) := hP
  · apply (mul_le_mul_right hn0).mp
    calc
      _ = (L : ℝ)*(199/200)^2*((O.card : ℝ)+(μ-1)*(n : ℝ)) := by rw [hO]; ring
      _ ≤ (O.card : ℝ) := hL
      _ = (1-P)*(n : ℝ) := hO

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.physical_quarter_six_high_modes
