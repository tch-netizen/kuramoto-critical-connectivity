import WeakShiftFlow
import WeakMassCapacity

open scoped BigOperators
namespace KuramotoCore.Round12.WeakStray
open TinyTrial QuarterRepair QuarterKernel RootStrayCompatibility

/-- The shifted probabilities give one pair of multipliers for all
physical stray tests, at the exact target density. -/
theorem weakShift_mass_capacity {n : ℕ} (hn : 0<n) (G : Graph n) [DecidableRel G.Adj]
    (B C : Finset (Fin n)) (j : Fin n → Fin 4)
    (ε : ℝ) (hε : 0<ε) (hsmall : ε≤1/10000000000000000000000)
    (hdegree : ∀ i,S7Explicit.mu0*(n : ℝ)≤(G.degree i : ℝ)+1)
    (hCB : C⊆B) (hbad : ((outside C).card:ℝ)≤3*ε*(n:ℝ))
    (hsize : ∀ l,(n:ℝ)/16≤((group C j l).card:ℝ))
    (hmax : ∀ l,(group C j l).card≤(group C j 0).card)
    (h13 : (group C j 3).card≤(group C j 1).card)
    (F : ℝ) (V : (l : Fin 4) → retainedQuarterVertices C j l → retainedQuarterVertices C j (l+1) → ℝ)
    (hV : ∀ l a b,V l a b≤edge G a.val b.val)
    (hflow : ∀ l,(∑ a,repairedDegree C j V l a)=F)
    (hfloor : ∀ l a,(S7Explicit.mu0-48004*ε)*(C.card : ℝ)-((group C j l).card : ℝ)≤2*repairedDegree C j V l a) :
    let X := fun l => ((group C j l).card:ℝ)/(C.card:ℝ)
    let Δ := 48004*ε
    let Y := weakShift X Δ
    let γ := 200*Δ+3*ε
    let E := Y 0+γ
    let O := Y 1+γ
    let ν := S7Explicit.mu0-γ
    ∃ (s : Fin 3) (r : Fin 4→ℝ),
      (∀i,0≤r i) ∧ (∑i,r i)=1 ∧ mass s r=Y ∧
      0<E ∧ 0<O ∧ 0<ν-E-O ∧
      ((group B j 0).card : ℝ)≤E*(n:ℝ) ∧ ((group B j 2).card : ℝ)≤E*(n:ℝ) ∧
      ((group B j 1).card : ℝ)≤O*(n:ℝ) ∧ ((group B j 3).card : ℝ)≤O*(n:ℝ) ∧
      1/2≤ν ∧ (∀ i,ν*(n:ℝ)+((outside B).card:ℝ)≤(G.degree i:ℝ)+1) ∧
      (1/4≤cosWeight s r ∧ cosWeight s r≤1) ∧ (1/4≤sinWeight s r ∧ sinWeight s r≤1) ∧
      (cosWeight s r+sinWeight s r+1/800000)*E^2≤4*sinWeight s r*O*(ν-E-O) ∧
      (cosWeight s r+sinWeight s r+1/800000)*O^2≤4*cosWeight s r*E*(ν-E-O) := by
  let X := fun l => ((group C j l).card:ℝ)/(C.card:ℝ)
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hgroup (l : Fin 4) : 0<((group C j l).card:ℝ) :=
    lt_of_lt_of_le (by positivity : (0:ℝ)<(n:ℝ)/16) (hsize l)
  have hC : (0:ℝ)<C.card := by
    have hh : ((group C j 0).card:ℝ)≤C.card := by
      exact_mod_cast Finset.card_filter_le C (fun i => j i=0)
    exact (hgroup 0).trans_le hh
  let Δ := 48004*ε
  let Y := weakShift X Δ
  let γ := 200*Δ+3*ε
  have hΔ : 0≤Δ := by dsimp [Δ]; positivity
  have hΔu : Δ≤1/100000 := by dsimp [Δ]; linarith only [hsmall]
  have hγ : 0≤γ := by dsimp [γ]; positivity
  have hγu : γ≤1/6000000 := by dsimp [γ,Δ]; linarith only [hsmall]
  obtain ⟨hX,hs,hF,_,_⟩ := normalized_repaired_geometry C j V F (S7Explicit.mu0-Δ) hC hgroup
    (fun l a b => (hV l a b).trans (edge_le_one G a.val b.val)) hflow hfloor
  have hXmax (l : Fin 4) : X l≤X 0 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hmax l) hC.le
  have hX13 : X 3≤X 1 := div_le_div_of_nonneg_right (by exact_mod_cast h13) hC.le
  obtain ⟨hY,hYs,hYF⟩ := weakShift_flow X (F/(C.card:ℝ)^2) Δ hΔ hΔu hX hs hXmax hF
  obtain ⟨hn1,hn3⟩ := common_flow_neighbor_bounds S7Explicit.mu0
    (Y 0*(S7Explicit.mu0-Y 0)/2) Y hY hYF
  have hYmax (l : Fin 4) : Y l≤Y 0 := weakShift_order X Δ hΔu (hXmax l)
  have hY13 : Y 3≤Y 1 := weakShift_order X Δ hΔu hX13
  have hYF2 : Y 0*(S7Explicit.mu0-Y 0)/2≤Y 2*Y 3 := (hYF 2).2
  obtain ⟨s,r,hr,hrs,hrep,ha,hb,hf,hg⟩ := ordered_compatibility Y hYs hYmax hY13 hn1 hn3 hYF2
  have hX1 (i : Fin 4) : 0≤X i ∧ X i≤1 := by
    have hh : X i≤∑l,X l := Finset.single_le_sum (fun l _ => (hX l).le) (Finset.mem_univ i)
    exact ⟨(hX i).le,hh.trans hs.le⟩
  have hY1 (i : Fin 4) : Y i≤1 := by
    have hh : Y i≤∑l,Y l := Finset.single_le_sum (fun l _ => (hY l).le) (Finset.mem_univ i)
    exact hh.trans hYs.le
  obtain ⟨hd,hfirst,hsecond⟩ := weak_capacity_slacks (Y 0) (Y 1) (cosWeight s r) (sinWeight s r)
    γ ⟨hY 0,hY1 0⟩ ⟨hY 1,hY1 1⟩ ha hb hf hg hγ hγu
  have hcap (i k : Fin 4) (hik : (group C j i).card≤(group C j k).card) :
      ((group B j i).card : ℝ)≤(Y k+γ)*(n:ℝ) := by
    apply (weak_group_capacity B C j hC ε hbad i k hik).trans
    apply mul_le_mul_of_nonneg_right _ hnR.le
    change X k+3*ε≤Y k+γ
    have hh : -(200*Δ)≤Y k-X k := (abs_le.mp (weakShift_close X Δ hΔ hX1 k)).1
    dsimp only [γ]
    linarith only [hh]
  refine ⟨s,r,hr,hrs,hrep,add_pos_of_pos_of_nonneg (hY 0) hγ,
    add_pos_of_pos_of_nonneg (hY 1) hγ,hd,hcap 0 0 le_rfl,hcap 2 0 (hmax 2),
    hcap 1 1 le_rfl,hcap 3 1 h13,?_,?_,ha,hb,hfirst,hsecond⟩
  · change 1/2≤S7Explicit.mu0-γ
    linarith only [S7Explicit.mu0_bounds.1,hγu]
  · intro i
    have hbeta : ((outside B).card:ℝ)≤((outside C).card:ℝ) := by
      have hbc : C.card≤B.card := Finset.card_le_card hCB
      have hc := outside_card_add C
      have hb' := outside_card_add B
      exact_mod_cast (show (outside B).card≤(outside C).card by omega)
    change (S7Explicit.mu0-γ)*(n:ℝ)+((outside B).card:ℝ)≤_
    dsimp only [γ]
    linarith only [hbeta,hbad,hdegree i,mul_nonneg hΔ hnR.le]

end KuramotoCore.Round12.WeakStray

#print axioms KuramotoCore.Round12.WeakStray.weakShift_mass_capacity
