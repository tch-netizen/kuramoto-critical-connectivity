import QuarterFiniteSchur

open scoped BigOperators

namespace KuramotoCore.QuarterRepair

open Round12.TinyTrial QuarterKernel

theorem retained_adjacent_degree_lower {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    (B : Finset (Fin n)) (j : Fin n → Fin 4) (μ ε : ℝ)
    (hdegree : ∀ a,μ*(n : ℝ)≤(G.degree a : ℝ)+1)
    (hop : ∀ a∈B,fullOppositeRow G j a≤ε*(n : ℝ))
    (hbad : ((outside B).card : ℝ)≤3*ε*(n : ℝ)) (a : Fin n) (ha : a∈B) :
    (μ-4*ε)*(n : ℝ)-((group B j (j a)).card : ℝ)≤
      mainWeight G B j a (j a+1)+mainWeight G B j a (j a+3) := by
  have htotal := mainWeight_total_ge_degree_sub_outside G B j a
  rw [sum_fin_four_shift _ (j a)] at htotal
  have hown := mainWeight_own_add_one_le_card G B j a ha
  have hopp := mainWeight_subset G B Finset.univ (Finset.subset_univ B) j a (j a+2)
  change mainWeight G B j a (j a+2)≤fullOppositeRow G j a at hopp
  nlinarith only [htotal,hown,hopp,hop a ha,hbad,hdegree a]

theorem retained_adjacent_degree_upper {n : ℕ} (G : Graph n)
    (B : Finset (Fin n)) (j : Fin n → Fin 4) (a : Fin n) :
    mainWeight G B j a (j a+1)+mainWeight G B j a (j a+3)≤(n : ℝ) := by
  have he := sum_mainWeight G B j a
  rw [sum_fin_four_shift _ (j a)] at he
  have hs : (∑ b ∈ B,edge G a b)≤(B.card : ℝ) := by
    calc
      _≤∑ _b∈B,(1 : ℝ) := Finset.sum_le_sum (fun b _ => edge_le_one G a b)
      _=_ := by simp
  have hb : (B.card : ℝ)≤n := by exact_mod_cast (show B.card≤n by simpa using Finset.card_le_univ B)
  linarith only [he,hs,hb,mainWeight_nonneg G B j a (j a),mainWeight_nonneg G B j a (j a+2)]

theorem repaired_degree_floor_next {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    (B : Finset (Fin n)) (j : Fin n → Fin 4) (μ ε : ℝ) (hε : 0≤ε)
    (hdegree : ∀ a,μ*(n : ℝ)≤(G.degree a : ℝ)+1)
    (hop : ∀ a∈B,fullOppositeRow G j a≤ε*(n : ℝ))
    (hbad : ((outside B).card : ℝ)≤3*ε*(n : ℝ))
    (V : (l : Fin 4) → retainedQuarterVertices B j l → retainedQuarterVertices B j (l+1) → ℝ)
    (hretain : ∀ l a b,(1-48000*ε)*edge G a.val b.val≤V l a b)
    (hbal : ∀ l b,(∑ a,V l a b)=∑ c,V (l+1) b c)
    (l : Fin 4) (b : retainedQuarterVertices B j (l+1)) :
    (μ-48004*ε)*(n : ℝ)-((group B j (l+1)).card : ℝ)≤
      2*repairedDegree B j V (l+1) b := by
  have hb := Finset.mem_filter.mp b.property
  have hl : (l+1)+3=l := by fin_cases l <;> decide
  have hp : (1-48000*ε)*mainWeight G B j b.val ((l+1)+1)≤repairedDegree B j V (l+1) b := by
    rw [← retainedQuarter_sum G B j b.val ((l+1)+1),Finset.mul_sum]
    exact Finset.sum_le_sum (fun c _ => hretain (l+1) b c)
  have hq : (1-48000*ε)*mainWeight G B j b.val l≤repairedDegree B j V (l+1) b := by
    rw [← retainedQuarter_sum G B j b.val l,Finset.mul_sum]
    change (∑ a : retainedQuarterVertices B j l,(1-48000*ε)*edge G b.val a.val)≤∑ c,V (l+1) b c
    rw [← hbal l b]
    apply Finset.sum_le_sum
    intro a _ha
    rw [edge_symm G b.val a.val]
    exact hretain l a b
  have hlo := retained_adjacent_degree_lower G B j μ ε hdegree hop hbad b.val hb.1
  have hhi := retained_adjacent_degree_upper G B j b.val
  rw [hb.2,hl] at hlo hhi
  have hm := mul_le_mul_of_nonneg_left hhi (show 0≤48000*ε by positivity)
  nlinarith only [hp,hq,hlo,hm]

/-- The repaired parent retains the sharp closed-degree floor, up to a
fully explicit loss from trimming, opposite edges, and fractional deletion. -/
theorem repaired_degree_floor {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    (B : Finset (Fin n)) (j : Fin n → Fin 4) (μ ε : ℝ) (hε : 0≤ε)
    (hdegree : ∀ a,μ*(n : ℝ)≤(G.degree a : ℝ)+1)
    (hop : ∀ a∈B,fullOppositeRow G j a≤ε*(n : ℝ))
    (hbad : ((outside B).card : ℝ)≤3*ε*(n : ℝ))
    (V : (l : Fin 4) → retainedQuarterVertices B j l → retainedQuarterVertices B j (l+1) → ℝ)
    (hretain : ∀ l a b,(1-48000*ε)*edge G a.val b.val≤V l a b)
    (hbal : ∀ l b,(∑ a,V l a b)=∑ c,V (l+1) b c) :
    ∀ l a,(μ-48004*ε)*(n : ℝ)-((group B j l).card : ℝ)≤2*repairedDegree B j V l a := by
  intro l a
  fin_cases l
  · exact repaired_degree_floor_next G B j μ ε hε hdegree hop hbad V hretain hbal 3 a
  · exact repaired_degree_floor_next G B j μ ε hε hdegree hop hbad V hretain hbal 0 a
  · exact repaired_degree_floor_next G B j μ ε hε hdegree hop hbad V hretain hbal 1 a
  · exact repaired_degree_floor_next G B j μ ε hε hdegree hop hbad V hretain hbal 2 a

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.repaired_degree_floor
