import NearQuarterParentGeometry
import TypedQuarterRepair

open scoped BigOperators

namespace KuramotoCore.Round12.TinyTrial

def retainedQuarterVertices {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4) (l : Fin 4) :=
  {a : Fin n // a∈group B j l}

instance retainedQuarterFintype {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4) (l : Fin 4) :
    Fintype (retainedQuarterVertices B j l) := inferInstanceAs (Fintype (group B j l))

theorem retainedQuarter_sum {n : ℕ} (G : Graph n) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (a : Fin n) (l : Fin 4) :
    (∑ b : retainedQuarterVertices B j l,edge G a b.val)=mainWeight G B j a l := by
  classical
  change (∑ b : group B j l,edge G a b.val)=_
  rw [Finset.sum_coe_sort]
  simp only [group,Finset.sum_filter,mainWeight]

/-- Actual retained vertex sets admit an exactly balanced fractional repair.
Only adjacent edge weights are altered by this theorem. -/
theorem retained_quarter_repair {n : ℕ} (hn : 0<n) (G : Graph n) [DecidableRel G.Adj]
    (B : Finset (Fin n)) (j : Fin n → Fin 4) (μ ε : ℝ)
    (hε : 0≤ε) (hsmall : 48000*ε≤1)
    (hμ : 9+45*ε≤13*μ) (hsize : 33/16+6*ε≤3*μ)
    (hdegree : ∀ a,μ*(n : ℝ)≤(G.degree a : ℝ)+1)
    (hrep : ∀ l,∃ a,a∈B ∧ j a=l)
    (hop : ∀ a∈B,fullOppositeRow G j a≤ε*(n : ℝ))
    (hbad : ((outside B).card : ℝ)≤3*ε*(n : ℝ))
    (hbal : ∀ a∈B,|mainWeight G B j a (j a+1)-mainWeight G B j a (j a+3)|≤5*ε*(n : ℝ)) :
    ∃ (F : ℝ) (t : (l : Fin 4) → retainedQuarterVertices B j l → ℝ)
      (V : (l : Fin 4) → retainedQuarterVertices B j l → retainedQuarterVertices B j (l+1) → ℝ),
      (∀ l,(∑ a,t l a)=F) ∧
      (∀ l a b,0≤V l a b ∧ V l a b≤edge G a.val b.val ∧
        (1-48000*ε)*edge G a.val b.val≤V l a b) ∧
      (∀ l a,(∑ b,V l a b)=(1-24000*ε)*t l a) ∧
      (∀ l b,(∑ a,V l a b)=(1-24000*ε)*t (l+1) b) := by
  classical
  let A := retainedQuarterVertices B j
  let W := fun (l : Fin 4) (a : A l) (b : A (l+1)) => edge G a.val b.val
  let p := fun (l : Fin 4) (a : A l) => mainWeight G B j a.val (l+1)
  let q := fun (l : Fin 4) (a : A l) => mainWeight G B j a.val (l+3)
  have hcard (l : Fin 4) : Fintype.card (A l)=(group B j l).card := Fintype.card_coe _
  have hA (l : Fin 4) : 0<Fintype.card (A l) := by
    obtain ⟨a,ha,hja⟩ := hrep l
    rw [hcard]
    exact Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,hja⟩⟩
  have hT : (0 : ℝ)<n := by exact_mod_cast hn
  have hs (l : Fin 4) : (n : ℝ)/16≤(Fintype.card (A l) : ℝ) ∧
      (Fintype.card (A l) : ℝ)≤n := by
    rw [hcard]
    constructor
    · have hl := nearQuarter_retained_group_lower G B j μ ε hdegree hrep hop hbad l
      have hh := mul_le_mul_of_nonneg_right hsize hT.le
      nlinarith only [hl,hh]
    · exact_mod_cast (show (group B j l).card≤n by simpa using Finset.card_le_univ (group B j l))
  have hrow : ∀ l a,(5/8 : ℝ)*(Fintype.card (A (l+1)) : ℝ)≤∑ b,W l a b := by
    intro l a
    have ha := Finset.mem_filter.mp a.property
    have hd := (nearQuarter_adjacent_density G B j μ ε hμ hdegree hrep hop hbad hbal a.val ha.1).1
    rw [ha.2] at hd
    rw [hcard]
    dsimp [W]
    rw [retainedQuarter_sum]
    exact hd
  have hcol : ∀ l b,(5/8 : ℝ)*(Fintype.card (A l) : ℝ)≤∑ a,W l a b := by
    intro l b
    have hb := Finset.mem_filter.mp b.property
    have hd := (nearQuarter_adjacent_density G B j μ ε hμ hdegree hrep hop hbad hbal b.val hb.1).2
    rw [hb.2] at hd
    have hl : (l+1)+3=l := by fin_cases l <;> decide
    rw [hl] at hd
    rw [hcard]
    dsimp [W]
    simp_rw [edge_symm G _ b.val]
    rw [retainedQuarter_sum]
    exact hd
  have hp : ∀ l a,p l a=∑ b,W l a b := by
    intro l a
    exact (retainedQuarter_sum G B j a.val (l+1)).symm
  have hq : ∀ l b,q (l+1) b=∑ a,W l a b := by
    intro l b
    dsimp [q,W]
    have hl : (l+1)+3=l := by fin_cases l <;> decide
    rw [hl]
    simp_rw [edge_symm G _ b.val]
    exact (retainedQuarter_sum G B j b.val l).symm
  have hnear : ∀ l a,|p l a-q l a|≤(5*ε)*(n : ℝ) := by
    intro l a
    have ha := Finset.mem_filter.mp a.property
    have hh := hbal a.val ha.1
    rw [ha.2] at hh
    exact hh
  obtain ⟨F,t,V,ht,hV,hr,hc⟩ := QuarterRepair.typed_four_quarter_repair A hA (n : ℝ) (5*ε)
    hT (by positivity) (by linarith only [hsmall]) hs W
    (fun _ a b => edge_nonneg G a.val b.val) (fun _ a b => edge_le_one G a.val b.val)
    hrow hcol p q hp hq hnear
  refine ⟨F,t,V,ht,?_,?_,?_⟩
  · intro l a b
    have hh := hV l a b
    change 0≤V l a b ∧ V l a b≤edge G a.val b.val ∧
      (1-9600*(5*ε))*edge G a.val b.val≤V l a b at hh
    rw [show 1-9600*(5*ε)=1-48000*ε by ring] at hh
    exact hh
  · intro l a
    have hh := hr l a
    rw [show 1-4800*(5*ε)=1-24000*ε by ring] at hh
    exact hh
  · intro l b
    have hh := hc l b
    rw [show 1-4800*(5*ε)=1-24000*ε by ring] at hh
    exact hh

end KuramotoCore.Round12.TinyTrial

#print axioms KuramotoCore.Round12.TinyTrial.retained_quarter_repair
