import FourQuarterSupport

open scoped BigOperators

namespace KuramotoCore.Round12.TinyTrial

theorem mainWeight_own_add_one_le_card {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (a : Fin n) (ha : a∈B) :
    mainWeight G B j a (j a)+1≤((group B j (j a)).card : ℝ) := by
  classical
  let S := group B j (j a)
  have hmem : a∈S := Finset.mem_filter.mpr ⟨ha,rfl⟩
  have he := Finset.sum_erase_add (s:=S) (f:=fun b => edge G a b) hmem
  change (∑ b ∈ S.erase a,edge G a b)+edge G a a=(∑ b ∈ S,edge G a b) at he
  have hself : edge G a a=0 := by simp [edge]
  rw [hself,add_zero] at he
  have hsum : (∑ b ∈ S.erase a,edge G a b)≤((S.erase a).card : ℝ) := by
    calc
      _ ≤ ∑ _b ∈ S.erase a,(1 : ℝ) := Finset.sum_le_sum (fun b _ => edge_le_one G a b)
      _ = _ := by simp
  have hc : ((S.erase a).card : ℝ)+1=(S.card : ℝ) := by
    exact_mod_cast Finset.card_erase_add_one hmem
  have hid : (∑ b ∈ S,edge G a b)=mainWeight G B j a (j a) := by
    simp only [S,group,Finset.sum_filter,mainWeight]
  rw [hid] at he
  change mainWeight G B j a (j a)+1≤(S.card : ℝ)
  linarith only [he,hsum,hc]

theorem nearQuarter_boundary_mass {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    (B : Finset (Fin n)) (j : Fin n → Fin 4) (μ ε : ℝ)
    (hdegree : ∀ a,μ*(n : ℝ)≤(G.degree a : ℝ)+1)
    (hop : ∀ a∈B,fullOppositeRow G j a≤ε*(n : ℝ))
    (hbad : ((outside B).card : ℝ)≤3*ε*(n : ℝ))
    (hbal : ∀ a∈B,|mainWeight G B j a (j a+1)-mainWeight G B j a (j a+3)|≤5*ε*(n : ℝ))
    (a : Fin n) (ha : a∈B)
    (hzero : ((group B j (j a+1)).card : ℝ)=0 ∨ ((group B j (j a+3)).card : ℝ)=0) :
    (μ-9*ε)*(n : ℝ)≤((group B j (j a)).card : ℝ) := by
  have htotal := mainWeight_total_ge_degree_sub_outside G B j a
  rw [sum_fin_four_shift _ (j a)] at htotal
  have hown := mainWeight_own_add_one_le_card G B j a ha
  have hopp := mainWeight_subset G B Finset.univ (Finset.subset_univ B) j a (j a+2)
  change mainWeight G B j a (j a+2)≤fullOppositeRow G j a at hopp
  have hb := abs_le.mp (hbal a ha)
  rcases hzero with hz|hz
  · have hp := mainWeight_le_group_card G B j a (j a+1)
    rw [hz] at hp
    nlinarith only [htotal,hown,hopp,hop a ha,hbad,hdegree a,hb.1,hp]
  · have hp := mainWeight_le_group_card G B j a (j a+3)
    rw [hz] at hp
    nlinarith only [htotal,hown,hopp,hop a ha,hbad,hdegree a,hb.2,hp]

/-- For a dense approximately balanced retained graph, either all quarters
occur, or every retained vertex belongs to one quarter. -/
theorem nearQuarter_support_dichotomy {n : ℕ} (hn : 0<n) (G : Graph n)
    [DecidableRel G.Adj] (B : Finset (Fin n)) (j : Fin n → Fin 4) (μ ε : ℝ)
    (hhalf : 1/2<μ-9*ε)
    (hdegree : ∀ a,μ*(n : ℝ)≤(G.degree a : ℝ)+1)
    (hop : ∀ a∈B,fullOppositeRow G j a≤ε*(n : ℝ))
    (hbad : ((outside B).card : ℝ)≤3*ε*(n : ℝ))
    (hbal : ∀ a∈B,|mainWeight G B j a (j a+1)-mainWeight G B j a (j a+3)|≤5*ε*(n : ℝ)) :
    (∀ l,∃ a,a∈B ∧ j a=l) ∨ (∃ l,∀ a∈B,j a=l) := by
  classical
  let X := fun l => ((group B j l).card : ℝ)
  have hX : ∀ l,0≤X l := fun l => Nat.cast_nonneg _
  have hs : (∑ l,X l)=(B.card : ℝ) := group_card_sum B j
  have hb : ∀ l,0<X l → (X (l+1)=0 ∨ X (l+3)=0) → (B.card : ℝ)/2<X l := by
    intro l hl hz
    change (0 : ℝ)<(group B j l).card at hl
    have hcard : 0<(group B j l).card := by exact_mod_cast hl
    obtain ⟨a,ha⟩ := Finset.card_pos.mp hcard
    have ham := Finset.mem_filter.mp ha
    have hh := nearQuarter_boundary_mass G B j μ ε hdegree hop hbad hbal a ham.1
      (by simpa only [ham.2] using hz)
    rw [ham.2] at hh
    have hnR : (0 : ℝ)<n := by exact_mod_cast hn
    have hm := mul_lt_mul_of_pos_right hhalf hnR
    have hc : (B.card : ℝ)≤n := by
      exact_mod_cast (show B.card≤n by simpa using Finset.card_le_univ B)
    change (B.card : ℝ)/2<((group B j l).card : ℝ)
    nlinarith only [hh,hm,hc]
  rcases QuarterRepair.four_mass_support_dichotomy X (B.card : ℝ) hX hs hb with hp|hp
  · left
    intro l
    have hh := hp l
    change (0 : ℝ)<(group B j l).card at hh
    have hc : 0<(group B j l).card := by exact_mod_cast hh
    obtain ⟨a,ha⟩ := Finset.card_pos.mp hc
    exact ⟨a,(Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2⟩
  · right
    obtain ⟨l,hl⟩ := hp
    refine ⟨l,?_⟩
    intro a ha
    by_contra hne
    have hz := hl (j a) hne
    have hc : 0<(group B j (j a)).card :=
      Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
    have hcR : (0 : ℝ)<(group B j (j a)).card := by exact_mod_cast hc
    change ((group B j (j a)).card : ℝ)=0 at hz
    linarith only [hz,hcR]

end KuramotoCore.Round12.TinyTrial

#print axioms KuramotoCore.Round12.TinyTrial.nearQuarter_support_dichotomy
