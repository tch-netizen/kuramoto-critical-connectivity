import NearQuarterTorque
import QuarterDenseParent
import TinyCentering

open scoped BigOperators

namespace KuramotoCore.Round12.TinyTrial

open QuarterKernel

noncomputable def oppositeGoodSet {n : ℕ} (G : Graph n) (j : Fin n → Fin 4) (ε : ℝ) :
    Finset (Fin n) := Finset.univ.filter (fun a => fullOppositeRow G j a≤ε*(n : ℝ))

theorem oppositeGoodSet_row {n : ℕ} (G : Graph n) (j : Fin n → Fin 4) (ε : ℝ)
    (a : Fin n) (ha : a∈oppositeGoodSet G j ε) : fullOppositeRow G j a≤ε*(n : ℝ) :=
  (Finset.mem_filter.mp ha).2

theorem oppositeGoodSet_outside {n : ℕ} (G : Graph n) (j : Fin n → Fin 4) (ε : ℝ) :
    outside (oppositeGoodSet G j ε)=
      Finset.univ.filter (fun a => ε*(n : ℝ)<fullOppositeRow G j a) := by
  classical
  ext a
  simp [outside,oppositeGoodSet]

theorem localMinimum_goodSet_card {n : ℕ} (hn : 0<n) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (α : ℝ) (j : Fin n → Fin 4) (m : Fin n → ℤ) (t : Phase n)
    (hθ : ∀ a,θ a=α+QuarterSupport.angle (j a)+t a+(2*Real.pi)*(m a : ℝ))
    (ε : ℝ) (hε : 0<ε) (hsmall : ε≤1/50) (ht : ∀ a,|t a|≤ε) :
    ((outside (oppositeGoodSet G j ε)).card : ℝ)≤3*ε*(n : ℝ) := by
  rw [oppositeGoodSet_outside]
  exact localMinimum_opposite_trim_card hn G h α j m t hθ ε hε hsmall ht

theorem group_card_sum {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4) :
    (∑ l,((group B j l).card : ℝ))=(B.card : ℝ) := by
  classical
  have he (l : Fin 4) : ((group B j l).card : ℝ)=∑ a ∈ B,if j a=l then (1 : ℝ) else 0 := by
    simp [group,Finset.sum_boole]
  simp_rw [he]
  rw [Finset.sum_comm]
  simp

theorem mainWeight_subset {n : ℕ} (G : Graph n) (B C : Finset (Fin n))
    (hBC : B⊆C) (j : Fin n → Fin 4) (a : Fin n) (l : Fin 4) :
    mainWeight G B j a l≤mainWeight G C j a l := by
  classical
  unfold mainWeight
  exact Finset.sum_le_sum_of_subset_of_nonneg hBC (fun b _ _ => by
    split_ifs
    · exact edge_nonneg G a b
    · exact le_rfl)

theorem fullOppositeRow_eq_closed {n : ℕ} (G : Graph n) (j : Fin n → Fin 4) (a : Fin n) :
    fullOppositeRow G j a=closedQuarterFlow G j a (j a+2) := by
  rw [closedQuarterFlow_eq]
  have hn : j a≠j a+2 := by generalize j a=l; fin_cases l <;> decide
  simp only [hn,if_false,add_zero]
  rfl

/-- The presence of one retained representative in each quarter turns an
opposite-degree bound into a mass cap, using actual graph degree. -/
theorem nearQuarter_group_upper {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    (B : Finset (Fin n)) (j : Fin n → Fin 4) (μ ε : ℝ)
    (hdegree : ∀ a,μ*(n : ℝ)≤(G.degree a : ℝ)+1)
    (hrep : ∀ l,∃ a,a∈B ∧ j a=l)
    (hop : ∀ a∈B,fullOppositeRow G j a≤ε*(n : ℝ)) (l : Fin 4) :
    ((group Finset.univ j l).card : ℝ)≤(1-μ+ε)*(n : ℝ) := by
  obtain ⟨a,ha,hja⟩ := hrep (l+2)
  have hlo := internalClosedDegree_lower G (quarterSet j l) μ hdegree a
  have hrow := hop a ha
  rw [fullOppositeRow_eq_closed,hja] at hrow
  have hl : (l+2)+2=l := by fin_cases l <;> decide
  rw [hl] at hrow
  change internalClosedDegree G (quarterSet j l) a≤ε*(n : ℝ) at hrow
  change ((quarterSet j l).card : ℝ)≤(1-μ+ε)*(n : ℝ)
  nlinarith only [hlo,hrow]

theorem nearQuarter_retained_group_lower {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    (B : Finset (Fin n)) (j : Fin n → Fin 4) (μ ε : ℝ)
    (hdegree : ∀ a,μ*(n : ℝ)≤(G.degree a : ℝ)+1)
    (hrep : ∀ l,∃ a,a∈B ∧ j a=l)
    (hop : ∀ a∈B,fullOppositeRow G j a≤ε*(n : ℝ))
    (hbad : ((outside B).card : ℝ)≤3*ε*(n : ℝ)) (l : Fin 4) :
    (3*μ-2-6*ε)*(n : ℝ)≤((group B j l).card : ℝ) := by
  have hsum : (∑ l,((group Finset.univ j l).card : ℝ))=(n : ℝ) := by
    simpa using group_card_sum (Finset.univ : Finset (Fin n)) j
  have hlo := four_mass_lower (fun l => ((group Finset.univ j l).card : ℝ))
    (n : ℝ) ((1-μ+ε)*(n : ℝ)) hsum
    (nearQuarter_group_upper G B j μ ε hdegree hrep hop) l
  have hc : ((group Finset.univ j l).card : ℝ)≤
      ((group B j l).card : ℝ)+((outside B).card : ℝ) := by
    exact_mod_cast (group_card_compare B j l).1
  nlinarith only [hlo,hc,hbad]

theorem sum_fin_four_shift (f : Fin 4 → ℝ) (l : Fin 4) :
    (∑ k,f k)=f l+f (l+1)+f (l+2)+f (l+3) := by
  simp only [Fin.sum_univ_succ]
  fin_cases l
  · change f 0+(f 1+(f 2+(f 3+0)))=f 0+f 1+f 2+f 3
    ring
  · change f 0+(f 1+(f 2+(f 3+0)))=f 1+f 2+f 3+f 0
    ring
  · change f 0+(f 1+(f 2+(f 3+0)))=f 2+f 3+f 0+f 1
    ring
  · change f 0+(f 1+(f 2+(f 3+0)))=f 3+f 0+f 1+f 2
    ring

/-- Both adjacent blocks of every retained vertex have density at least5/8,
under quantitative degree, torque, and opposite-edge losses. -/
theorem nearQuarter_adjacent_density {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    (B : Finset (Fin n)) (j : Fin n → Fin 4) (μ ε : ℝ)
    (hμ : 9+45*ε≤13*μ)
    (hdegree : ∀ a,μ*(n : ℝ)≤(G.degree a : ℝ)+1)
    (hrep : ∀ l,∃ a,a∈B ∧ j a=l)
    (hop : ∀ a∈B,fullOppositeRow G j a≤ε*(n : ℝ))
    (hbad : ((outside B).card : ℝ)≤3*ε*(n : ℝ))
    (hbal : ∀ a∈B,|mainWeight G B j a (j a+1)-mainWeight G B j a (j a+3)|≤5*ε*(n : ℝ))
    (a : Fin n) (ha : a∈B) :
    (5/8 : ℝ)*((group B j (j a+1)).card : ℝ)≤mainWeight G B j a (j a+1) ∧
    (5/8 : ℝ)*((group B j (j a+3)).card : ℝ)≤mainWeight G B j a (j a+3) := by
  have htotal := mainWeight_total_ge_degree_sub_outside G B j a
  rw [sum_fin_four_shift _ (j a)] at htotal
  have hown := mainWeight_subset G B Finset.univ (Finset.subset_univ B) j a (j a)
  have howncap := closedQuarterFlow_le_card G j a (j a)
  rw [closedQuarterFlow_eq] at howncap
  simp only [ite_true] at howncap
  have hopp := mainWeight_subset G B Finset.univ (Finset.subset_univ B) j a (j a+2)
  change mainWeight G B j a (j a+2)≤fullOppositeRow G j a at hopp
  have hcap := nearQuarter_group_upper G B j μ ε hdegree hrep hop
  have hcapB (l : Fin 4) : ((group B j l).card : ℝ)≤(1-μ+ε)*(n : ℝ) := by
    have hh : ((group B j l).card : ℝ)≤((group Finset.univ j l).card : ℝ) := by
      exact_mod_cast (group_card_compare B j l).2
    exact hh.trans (hcap l)
  have hbal' := abs_le.mp (hbal a ha)
  have hμn := mul_le_mul_of_nonneg_right hμ (Nat.cast_nonneg n : (0 : ℝ)≤_)
  change mainWeight G Finset.univ j a (j a)+1≤((group Finset.univ j (j a)).card : ℝ) at howncap
  constructor <;> nlinarith only [htotal,hown,howncap,hopp,hop a ha,hbad,hdegree a,
    hcap (j a),hcapB (j a+1),hcapB (j a+3),hbal'.1,hbal'.2,hμn]

end KuramotoCore.Round12.TinyTrial

#print axioms KuramotoCore.Round12.TinyTrial.nearQuarter_retained_group_lower
#print axioms KuramotoCore.Round12.TinyTrial.nearQuarter_adjacent_density
