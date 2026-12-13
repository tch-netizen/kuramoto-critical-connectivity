import WeakMassRepair
import RootStrayRobust

open scoped BigOperators
namespace KuramotoCore.Round12.WeakStray
open TinyTrial QuarterRepair QuarterKernel RootStrayCompatibility

theorem weak_group_capacity {n : ℕ} (B C : Finset (Fin n)) (j : Fin n → Fin 4)
    (hC : 0<(C.card:ℝ)) (ε : ℝ) (hbad : ((outside C).card:ℝ)≤3*ε*(n:ℝ))
    (i k : Fin 4) (hik : (group C j i).card≤(group C j k).card) :
    ((group B j i).card:ℝ)≤(((group C j k).card:ℝ)/(C.card:ℝ)+3*ε)*(n:ℝ) := by
  have hi : ((group B j i).card:ℝ)≤((group Finset.univ j i).card:ℝ) := by
    exact_mod_cast (group_card_compare B j i).2
  have hc : ((group Finset.univ j i).card:ℝ)≤((group C j i).card:ℝ)+((outside C).card:ℝ) := by
    exact_mod_cast (group_card_compare C j i).1
  have hm : ((group C j i).card:ℝ)≤((group C j k).card:ℝ) := by exact_mod_cast hik
  have hcard : (C.card:ℝ)≤n := by
    exact_mod_cast (show C.card≤n by simpa using Finset.card_le_univ C)
  have hscale := mul_le_mul_of_nonneg_left hcard
    (show 0≤((group C j k).card:ℝ)/(C.card:ℝ) by positivity)
  rw [div_mul_cancel₀ _ (ne_of_gt hC)] at hscale
  nlinarith only [hi,hc,hm,hscale,hbad]

theorem weak_capacity_slacks (E O a b δ : ℝ)
    (hE : 0<E ∧ E≤1) (hO : 0<O ∧ O≤1)
    (ha : (1/4:ℝ)≤a ∧ a≤1) (hb : (1/4:ℝ)≤b ∧ b≤1)
    (hf : (1/100000:ℝ)≤4*b*O*(S7Explicit.mu0-E-O)-(a+b)*E^2)
    (hg : (1/100000:ℝ)≤4*a*E*(S7Explicit.mu0-E-O)-(a+b)*O^2)
    (hδ : 0≤δ) (hδmax : δ≤1/6000000) :
    0<S7Explicit.mu0-δ-(E+δ)-(O+δ) ∧
    (a+b+1/800000)*(E+δ)^2≤4*b*(O+δ)*(S7Explicit.mu0-δ-(E+δ)-(O+δ)) ∧
    (a+b+1/800000)*(O+δ)^2≤4*a*(E+δ)*(S7Explicit.mu0-δ-(E+δ)-(O+δ)) := by
  have ha0 : 0≤a := le_trans (by norm_num) ha.1
  have hb0 : 0≤b := le_trans (by norm_num) hb.1
  have hk0 : 0≤(a+b)*E^2 := mul_nonneg (add_nonneg ha0 hb0) (sq_nonneg E)
  have hp : 0<4*b*O := by
    have hbpos : 0<b := lt_of_lt_of_le (by norm_num) hb.1
    exact mul_pos (mul_pos (by norm_num) hbpos) hO.1
  have hd : 0<S7Explicit.mu0-E-O := by
    have hprod : 0<4*b*O*(S7Explicit.mu0-E-O) := by linarith only [hf,hk0]
    exact (mul_pos_iff_of_pos_left hp).mp hprod
  have hbo : b*O≤1 := by
    have hh := mul_le_mul hb.2 hO.2 hO.1.le (by norm_num : (0:ℝ)≤1)
    simpa only [one_mul] using hh
  have hbound := mul_le_mul_of_nonneg_right hbo hd.le
  have hdquant : (1/400000:ℝ)≤S7Explicit.mu0-E-O := by nlinarith only [hf,hk0,hbound]
  refine ⟨by linarith only [hdquant,hδmax],?_⟩
  have hc := IdealStar.compatible_weights_under_additive_loss S7Explicit.mu0 E O a b
    (1/100000) δ ⟨hE.1.le,hE.2⟩ ⟨hO.1.le,hO.2⟩ ⟨ha0,ha.2⟩ ⟨hb0,hb.2⟩ hd.le
    (by norm_num) ⟨hδ,by linarith only [hδmax]⟩ (by norm_num; exact hδmax) hf hg
  norm_num at hc
  exact hc

/-- The capacities count every main vertex, including those trimmed out of the
repaired parent. The same barycentric representation gives both multipliers. -/
theorem weak_mass_capacity {n : ℕ} (hn : 0<n) (G : Graph n) [DecidableRel G.Adj]
    (B C : Finset (Fin n)) (j : Fin n → Fin 4)
    (μ ε : ℝ) (hμ : S7Explicit.mu0≤μ-48004*ε) (hε : 0<ε) (hsmall : ε≤1/1000000000)
    (hdegree : ∀ i,μ*(n : ℝ)≤(G.degree i : ℝ)+1)
    (hCB : C⊆B) (hbad : ((outside C).card:ℝ)≤3*ε*(n:ℝ))
    (hsize : ∀ l,(n:ℝ)/16≤((group C j l).card:ℝ))
    (hmax : ∀ l,(group C j l).card≤(group C j 0).card)
    (h13 : (group C j 3).card≤(group C j 1).card)
    (F : ℝ) (V : (l : Fin 4) → retainedQuarterVertices C j l → retainedQuarterVertices C j (l+1) → ℝ)
    (hV : ∀ l a b,V l a b≤edge G a.val b.val)
    (hflow : ∀ l,(∑ a,repairedDegree C j V l a)=F)
    (hfloor : ∀ l a,(μ-48004*ε)*(C.card : ℝ)-((group C j l).card : ℝ)≤2*repairedDegree C j V l a) :
    let X := fun l => ((group C j l).card:ℝ)/(C.card:ℝ)
    let E := X 0+3*ε
    let O := X 1+3*ε
    let ν := S7Explicit.mu0-3*ε
    ∃ (s : Fin 3) (r : Fin 4→ℝ),
      (∀i,0≤r i) ∧ (∑i,r i)=1 ∧ mass s r=X ∧
      (∀i,X i*(S7Explicit.mu0-X i)/2≤F/(C.card:ℝ)^2 ∧ F/(C.card:ℝ)^2≤X i*X (i+1)) ∧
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
  have hfloor' : ∀ l a,S7Explicit.mu0*(C.card:ℝ)-((group C j l).card:ℝ)≤
      2*repairedDegree C j V l a := by
    intro l a
    linarith only [mul_le_mul_of_nonneg_right hμ hC.le,hfloor l a]
  obtain ⟨hX,hs,hF,hn1,hn3⟩ := normalized_repaired_geometry C j V F S7Explicit.mu0 hC hgroup
    (fun l a b => (hV l a b).trans (edge_le_one G a.val b.val)) hflow hfloor'
  have hXmax (l : Fin 4) : X l≤X 0 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hmax l) hC.le
  have hX13 : X 3≤X 1 := div_le_div_of_nonneg_right (by exact_mod_cast h13) hC.le
  have hXF : X 0*(S7Explicit.mu0-X 0)/2≤X 2*X 3 := (hF 0).1.trans (hF 2).2
  obtain ⟨s,r,hr,hrs,hrep,ha,hb,hf,hg⟩ := ordered_compatibility X hs hXmax hX13 hn1 hn3 hXF
  have hX1 (i : Fin 4) : X i≤1 := by
    have hh : X i≤∑l,X l := Finset.single_le_sum (fun l _ => (hX l).le) (Finset.mem_univ i)
    exact hh.trans hs.le
  have hδ : 0≤3*ε := by positivity
  obtain ⟨hd,hfirst,hsecond⟩ := weak_capacity_slacks (X 0) (X 1) (cosWeight s r) (sinWeight s r)
    (3*ε) ⟨hX 0,hX1 0⟩ ⟨hX 1,hX1 1⟩ ha hb hf hg hδ (by linarith only [hsmall])
  have hcap := weak_group_capacity B C j hC ε hbad
  refine ⟨s,r,hr,hrs,hrep,hF,add_pos_of_pos_of_nonneg (hX 0) hδ,
    add_pos_of_pos_of_nonneg (hX 1) hδ,hd,hcap 0 0 le_rfl,hcap 2 0 (hmax 2),
    hcap 1 1 le_rfl,hcap 3 1 h13,?_,?_,ha,hb,hfirst,hsecond⟩
  · linarith only [S7Explicit.mu0_bounds.1,hsmall]
  · intro i
    have hbeta : ((outside B).card:ℝ)≤((outside C).card:ℝ) := by
      have hbc : C.card≤B.card := Finset.card_le_card hCB
      have hc := outside_card_add C
      have hb' := outside_card_add B
      exact_mod_cast (show (outside B).card≤(outside C).card by omega)
    have hbase := mul_le_mul_of_nonneg_right
      (show S7Explicit.mu0≤μ by linarith only [hμ,hε]) hnR.le
    nlinarith only [hbeta,hbad,hbase,hdegree i]

end KuramotoCore.Round12.WeakStray

#print axioms KuramotoCore.Round12.WeakStray.weak_mass_capacity
