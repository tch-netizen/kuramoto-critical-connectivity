import WeakShiftShape
import WeightedRootNormalization
import TypedParentBounds
import QuarterNormalizedGeometry

open scoped BigOperators
namespace KuramotoCore.QuarterRepair
open Round12.TinyTrial QuarterKernel QuarterKernel.RootResponseControl

/-- A raw physical response evaluated using the shifted sector implies a
uniform mass estimate for the original retained groups. -/
theorem weakShift_physical {n : ℕ} (hn : 0<n)
    (B : Finset (Fin n)) (j : Fin n → Fin 4) (u : Phase n)
    (V : (l : Fin 4) → retainedQuarterVertices B j l → retainedQuarterVertices B j (l+1) → ℝ)
    (F Δ ε : ℝ) (s : Fin 3) (r : Fin 4→ℝ)
    (hsize : ∀ l,(n : ℝ)/16≤((group B j l).card : ℝ)) (hE : 0<retainedCliqueEnergy B j u)
    (hV : ∀ l a b,0≤V l a b ∧ V l a b≤1) (hF : 0<F)
    (hflow : ∀ l,(∑ a,repairedDegree B j V l a)=F)
    (hbal : ∀ l b,(∑ a,V l a b)=∑ c,V (l+1) b c)
    (hfloor : ∀ l a,(S7Explicit.mu0-Δ)*(B.card : ℝ)-((group B j l).card : ℝ)≤2*repairedDegree B j V l a)
    (hΔ : 0≤Δ) (hd : Δ≤1/100000)
    (hmax : ∀ i,(group B j i).card≤(group B j 0).card)
    (hr : ∀ v,0≤r v) (hrsum : (∑ v,r v)=1)
    (hrep : baryField (RootMassGeometry.massVertices s) r=
      weakShift (fun l => ((group B j l).card : ℝ)/(B.card : ℝ)) Δ)
    (hresponse :
      let A := retainedQuarterVertices B j
      let ρ := repairedDegree B j V
      let q := fun (l : Fin 4) (a : A l) => quarterProfile B j u a.val
      let S := fun l => ((group B j l).card : ℝ)
      let E := retainedCliqueEnergy B j u
      let T := parentSquare A q
      let Z := parentCorrectedDiag A ρ q F
      let C := parentCorrectedCross A V ρ q F
      (-ε)*E≤responsePair (cosResponse s r) S T (cosineMoment Z C) E+
        responsePair (sinResponse s r) S T (sineMoment Z C) E) :
    ∀i,|((group B j i).card : ℝ)/(B.card : ℝ)-RootMassGeometry.massVertices s 2 i|≤
      200*Δ+Real.sqrt (6000*(ε+112*weakShiftBound*(200*Δ))) := by
  let μ := S7Explicit.mu0-Δ
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hsz (l : Fin 4) : 0<(group B j l).card := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ)<(n:ℝ)/16) (hsize l))
  let A := retainedQuarterVertices B j
  let ρ := repairedDegree B j V
  let q := fun (l : Fin 4) (a : A l) => quarterProfile B j u a.val
  let S := fun l => ((group B j l).card : ℝ)
  let N : ℝ := B.card
  let E := retainedCliqueEnergy B j u
  let T := parentSquare A q
  let Z := parentCorrectedDiag A ρ q F
  let C := parentCorrectedCross A V ρ q F
  let d := fun l => max 0 ((μ*N-S l)/2)
  let b := fun l => min (S (l+1)) (S (l+3))
  let X := fun l => S l/N
  let t := fun l => N*T l/E
  let z := fun l => Z l/E
  let c := fun l => C l/E
  have hgroup : ∀ l,0<S l := by
    intro l
    dsimp only [S]
    exact_mod_cast hsz l
  have hN : 0<N := by
    have hh : S 0≤N := by
      change ((B.filter (fun a => j a=0)).card : ℝ)≤(B.card : ℝ)
      exact_mod_cast Finset.card_filter_le B (fun a => j a=0)
    exact (hgroup 0).trans_le hh
  have hcard (l : Fin 4) : (Fintype.card (A l) : ℝ)=S l := by
    have hh : Fintype.card (A l)=(group B j l).card := Fintype.card_coe _
    dsimp only [S]
    exact_mod_cast hh
  have hV1 : ∀ l a x,V l a x≤1 := fun l a x => (hV l a x).2
  have hcaps := typed_parent_neighbor_caps A V ρ (fun l a x => (hV l a x).1) hV1
    (fun _ _ => rfl) hbal
  have hlo : ∀ l a,d l≤ρ l a := fun l a =>
    positive_part_degree_floor N (S l) μ (ρ l a) (hcaps l a).1 (hfloor l a)
  have hhi : ∀ l a,ρ l a≤b l := by
    intro l a
    simpa only [hcard] using (hcaps l a).2
  have hdata := typed_parent_corrected_constraints A V ρ q F d b hF
    (fun l => le_max_left _ _) hV1 (fun _ _ => rfl) hbal hflow
    (quarterProfile_sum B j u hsz) hlo hhi
  have hT : ∀ l,0≤T l := hdata.1
  have ht : ∀ l,0≤t l := fun l => div_nonneg (mul_nonneg hN.le (hT l)) hE.le
  have henergy : (∑ l,S l*T l)=E := (quarterProfile_energy B j u hsz).symm
  have hnorm : (∑l,X l*t l)=1 := by
    dsimp only [X,t]
    simp_rw [normalized_profile_product _ _ _ _ (ne_of_gt hN)]
    rw [← Finset.sum_div,henergy,div_self (ne_of_gt hE)]
  have hcov : ∀ e y,0≤covarianceQuad X t z c e y := by
    intro e y
    rw [covariance_normalization S T Z C N E (ne_of_gt hN)]
    apply div_nonneg _ hE.le
    have hel : edgeLeft e=e := by fin_cases e <;> rfl
    have her : edgeRight e=e+1 := by fin_cases e <;> rfl
    rw [hel,her]
    have hh := hdata.2.2.2 e (y 0) (y 1)
    simpa only [hcard] using hh
  have hlow : ∀ i,((μ-X i)/2)*t i≤z i := by
    intro i
    apply le_trans (mul_le_mul_of_nonneg_right (normalized_positive_part_floor N (S i) μ hN) (ht i))
    change (d i/N)*(N*T i/E)≤Z i/E
    rw [normalized_profile_product _ _ _ _ (ne_of_gt hN)]
    exact div_le_div_of_nonneg_right (hdata.2.1 i) hE.le
  have hupp : ∀ i,z i≤X (RootMassGeometry.smallNeighbor i)*t i := by
    intro i
    have hsm : b i≤S (RootMassGeometry.smallNeighbor i) := by
      fin_cases i
      · exact min_le_right _ _
      · exact min_le_left _ _
      · exact min_le_left _ _
      · exact min_le_right _ _
    dsimp only [X,t,z]
    rw [normalized_profile_product _ _ _ _ (ne_of_gt hN)]
    exact div_le_div_of_nonneg_right
      ((hdata.2.2.1 i).trans (mul_le_mul_of_nonneg_right hsm (hT i))) hE.le
  have hgeom := normalized_repaired_geometry B j V F μ hN hgroup hV1 hflow hfloor
  have hXp : ∀ i,0<X i := hgeom.1
  have hX : ∀ i,X i≤1 := by
    intro i
    have hh : X i≤∑j,X j :=
      Finset.single_le_sum (fun j _ => (hXp j).le) (Finset.mem_univ i)
    exact hh.trans_eq hgeom.2.1
  have hcommon : ∀ i,X i*(μ-X i)/2≤F/N^2 ∧ F/N^2≤X i*X (i+1) := hgeom.2.2.1
  have hmax' (i : Fin 4) : X i≤X 0 :=
    div_le_div_of_nonneg_right (by dsimp only [S]; exact_mod_cast hmax i) hN.le
  have hY := weakShift_flow X (F/N^2) Δ hΔ hd hXp hgeom.2.1 hmax' hcommon
  let Y := weakShift X Δ
  have hflow' : ∀ e,0≤RootMassGeometry.flow Y (fun i => (S7Explicit.mu0-Y i)/2) e := by
    intro e
    have hel : edgeLeft e=e := by fin_cases e <;> rfl
    have her : edgeRight e=e+1 := by fin_cases e <;> rfl
    rw [RootMassGeometry.flow,hel,her]
    apply sub_nonneg.mpr
    change Y 0*((S7Explicit.mu0-Y 0)/2)≤Y e*Y (e+1)
    rw [← mul_div_assoc]
    exact (hY.2.2 e).2
  have hNn : N≤n := by
    dsimp only [N]
    exact_mod_cast (show B.card≤n by simpa using Finset.card_le_univ B)
  have hbound (i : Fin 4) : 1/16≤X i ∧ X i≤1 := by
    refine ⟨(le_div_iff₀ hN).mpr ?_,hX i⟩
    dsimp only [S]
    linarith only [hNn,hsize i]
  have hresp := weighted_root_pair_of_raw (cosResponse s r) (sinResponse s r) S T Z C N E ε
    hN hE hresponse
  exact weakShift_shape s r X t z c Δ ε hΔ hr hrsum hrep hflow' hbound ht hlow hupp
    hnorm hcov hresp

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.weakShift_physical
