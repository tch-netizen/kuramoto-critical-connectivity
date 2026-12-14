import SevenPhysics
import RationalEncoding
import RationalTemplateGraph
import RationalTemplateDiagonal

/-!
Strict finite witnesses from rational templates. The finite encoding
and degree bookkeeping follow RationalTemplateWitness and
RationalTemplateFull. At the two points where the static argument hides
the gap, retain instead the quantitative inequality and its pinned
vertex. All estimates on the fibers are imported from the static proof.
-/

open scoped BigOperators
open Dynamics.Quarter (StrictWitness Stationary GroundedGap stationary_iff_force
  second_eq_hessianForm sync_iff_synchronous)

namespace KuramotoCore.RationalTemplate

variable {n D : ℕ}

/-- The grounded fiber estimate transported to the labelled finite graph. -/
theorem encoded_stationary_gap [NeZero D]
    (a : Fin n → ℕ) (ha : ∀ i,0<a i) (K : Fin n → Fin n → ℕ)
    (hK : ∀ i j,K i j=K j i) (hK0 : ∀ i,K i i=0) (hKD : ∀ i j,K i j≤D)
    (x : Phase n) (ρ : Fin n → Fin n → ℝ) (θ : Phase n)
    (hx : ∀ i,0<x i) (hsum : ∑ i,x i=1)
    (hr : ∀ i j,ρ i j=(K i j:ℝ)/(D:ℝ))
    (hstat : ∀ i,(∑ j,ρ i j*x j*Real.sin (θ i-θ j))=0)
    (i0 : Fin n)
    (hpos : ∀ y : Phase n,y i0=0 → 0<(∑ i,(y i)^2) → 0<quotient x ρ θ y)
    (hcoef : ∀ i,0<coefficient x ρ θ i)
    {N : ℝ} (hN : 0<N)
    (hcard : ∀ i,(Fintype.card (RationalGraph.Fiber a D i):ℝ)=N*x i) :
    Stationary (RationalGraph.graph a D K hK) (RationalGraph.phase a D θ) ∧
    GroundedGap (RationalGraph.graph a D K hK) (RationalGraph.phase a D θ) := by
  let F := RationalGraph.Fiber a D
  let w := RationalGraph.weight a D K
  let b0 : F i0 := (⟨0,ha i0⟩,⟨0,NeZero.pos D⟩)
  have hρ : ∀ i j,ρ i j=ρ j i := by intro i j; rw [hr,hr,hK]
  have hrow : ∀ i j b,∑ c,w i j b c=ρ i j*(Fintype.card (F j):ℝ) := by
    intro i j b
    rw [hr]
    exact RationalGraph.weight_row a K hKD i j b
  have hcol : ∀ i j c,∑ b,w i j b c=ρ i j*(Fintype.card (F i):ℝ) := by
    intro i j c
    rw [hr]
    exact RationalGraph.weight_col a K hKD i j c
  obtain ⟨κ,hκ,hgap⟩ := exists_fiber_gap x ρ θ hx hsum hρ i0 hpos hcoef
    hN hcard w (RationalGraph.weight_nonneg a K) hrow hcol b0
  constructor
  · apply (stationary_iff_force _ _).mpr
    apply RationalGraph.graph_stationarity a K hK hKD θ
    intro i
    calc
      _ = N*∑ j,ρ i j*x j*Real.sin (θ i-θ j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [← hr,hcard]
        ring
      _ = 0 := by rw [hstat,mul_zero]
  · refine ⟨RationalGraph.labels a D ⟨i0,b0⟩,κ,hκ,?_⟩
    intro v hv
    rw [second_eq_hessianForm, RationalGraph.graph_hessian a K hK hK0]
    have h := hgap (fun i x => v (RationalGraph.labels a D ⟨i,x⟩)) hv
    have hs : (∑ i, ∑ x, (v (RationalGraph.labels a D ⟨i,x⟩))^2) = ∑ z, (v z)^2 := by
      have he := Equiv.sum_comp (RationalGraph.labels a D) (fun z => (v z)^2)
      simpa only [Fintype.sum_sigma] using he
    rwa [hs] at h

/-- Choose the enlargement after fixing the desired threshold. -/
theorem strict_of_rational_template {n : ℕ}
    (x : Fin n → ℚ) (ρ : Fin n → Fin n → ℚ) (θ : Phase n)
    (hx : ∀ i,0<x i) (hsum : ∑ i,x i=1)
    (hρ0 : ∀ i j,0≤ρ i j) (hρ1 : ∀ i j,ρ i j≤1)
    (hsym : ∀ i j,ρ i j=ρ j i) (hdiag : ∀ i,ρ i i=0)
    (hstat : ∀ i,(∑ j,(ρ i j:ℝ)*(x j:ℝ)*Real.sin (θ i-θ j))=0)
    (i0 : Fin n)
    (hpos : ∀ y : Phase n,y i0=0 → 0<(∑ i,(y i)^2) →
      0<quotient (fun i => (x i:ℝ)) (fun i j => (ρ i j:ℝ)) θ y)
    (hcoef : ∀ i,0<coefficient (fun i => (x i:ℝ)) (fun i j => (ρ i j:ℝ)) θ i)
    (hns : ¬Synchronous θ) (τ : ℝ)
    (hτ : ∀ i,τ<(x i:ℝ)+∑ j,(ρ i j:ℝ)*(x j:ℝ)) :
    ∃ N : ℕ, 2 ≤ N ∧ ∃ G : Graph N, τ ≤ connectivity G ∧ StrictWitness G := by
  classical
  obtain ⟨M,hM,a,ha,hsuma,haeq⟩ := RationalEncoding.exists_positive_mass_encoding x hx hsum
  obtain ⟨D,hD,K,hK,hK0,hKD,hreq⟩ :=
    RationalEncoding.exists_density_encoding ρ hρ0 hρ1 hsym hdiag
  letI : NeZero D := ⟨hD.ne'⟩
  let d : Fin n → ℝ := fun i => (x i:ℝ)+∑ j,(ρ i j:ℝ)*(x j:ℝ)
  obtain ⟨im,_,hmin⟩ := Finset.exists_min_image Finset.univ d
    (show (Finset.univ : Finset (Fin n)).Nonempty from ⟨i0,Finset.mem_univ i0⟩)
  have hgap : 0<d im-τ := sub_pos.mpr (hτ im)
  obtain ⟨m,hm⟩ := exists_nat_gt (max ((1-τ)/(d im-τ)) 2)
  have hm2 : (2:ℝ) < (m:ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
  have hmNat : 0 < m := by exact_mod_cast (lt_trans (by norm_num : (0:ℝ)<2) hm2)
  let b : Fin n → ℕ := fun i => a i*m
  let N : ℕ := RationalGraph.size b D
  have hN_eq : N=M*D*m := by
    dsimp [N,RationalGraph.size,b]
    rw [← Finset.sum_mul,hsuma]
    ring
  have hMD : 1≤M*D := Nat.mul_pos hM hD
  have hNm : m≤N := by rw [hN_eq]; nlinarith
  have hNRm : (m:ℝ)≤N := by exact_mod_cast hNm
  have hN2R : (2:ℝ)<N := hm2.trans_le hNRm
  have hN2 : 2≤N := by exact_mod_cast hN2R.le
  have hNp : 0<N := by omega
  have hNR : (0:ℝ)<N := by exact_mod_cast hNp
  have hb (i : Fin n) : 0<b i := Nat.mul_pos (ha i) hmNat
  have hcard (i : Fin n) :
      (Fintype.card (RationalGraph.Fiber b D i):ℝ)=(N:ℝ)*(x i:ℝ) := by
    simp only [RationalGraph.Fiber,Fintype.card_prod,Fintype.card_fin,b,Nat.cast_mul]
    rw [haeq,hN_eq]
    simp only [Nat.cast_mul]
    ring
  let G := RationalGraph.graph b D K hK
  let φ := RationalGraph.phase b D θ
  obtain ⟨hzero,hgapφ⟩ := encoded_stationary_gap b hb K hK hK0 hKD
    (fun i => (x i:ℝ)) (fun i j => (ρ i j:ℝ)) θ
    (fun i => by dsimp; exact_mod_cast hx i) (by dsimp; exact_mod_cast hsum)
    hreq hstat i0 hpos hcoef hNR hcard
  have hnonsync : ¬Synchronous φ := RationalGraph.phase_notSynchronous b hb hD θ hns
  have hdegree : (N:ℝ)*d im≤(minimumDegree G:ℝ)+1 := by
    letI : Nonempty (Fin N) := ⟨⟨0,hNp⟩⟩
    obtain ⟨v,hv⟩ := G.exists_minimal_degree_vertex
    have hmd : minimumDegree G=G.minDegree := by unfold minimumDegree; congr 1
    rw [hmd,hv]
    change (N:ℝ)*d im≤((RationalGraph.graph b D K hK).degree v:ℝ)+1
    rw [encoded_degree_closed b K hK hK0 hKD (fun i => (x i:ℝ))
      (fun i j => (ρ i j:ℝ)) hreq (N:ℝ) hcard]
    exact mul_le_mul_of_nonneg_left
      (hmin (((RationalGraph.labels b D).symm v).1) (Finset.mem_univ _)) hNR.le
  have hratio : τ≤((N:ℝ)*d im-1)/((N:ℝ)-1) := by
    have hmfrac : (1-τ)/(d im-τ)<(m:ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
    have hmul : 1-τ<(m:ℝ)*(d im-τ) := (div_lt_iff₀ hgap).mp hmfrac
    have hscale := mul_le_mul_of_nonneg_right hNRm hgap.le
    apply (le_div_iff₀ (show 0<(N:ℝ)-1 by linarith only [hN2R])).mpr
    nlinarith only [hmul,hscale]
  have hconn : ((N:ℝ)*d im-1)/((N:ℝ)-1)≤connectivity G := by
    unfold connectivity
    rw [Nat.cast_sub (by omega : 1≤N),Nat.cast_one]
    exact div_le_div_of_nonneg_right (by linarith only [hdegree]) (by linarith only [hN2R])
  exact ⟨N,hN2,G,hratio.trans hconn,φ,hzero,hgapφ,fun h => hnonsync ((sync_iff_synchronous φ).mp h)⟩

/-- The seven-cluster density has diagonal one. Removing the clique
diagonal passes to the cross-density interface without losing the gap. -/
theorem strict_of_full_template {n : ℕ}
    (x : Fin n → ℚ) (P : Fin n → Fin n → ℚ) (θ : Phase n)
    (hx : ∀ i,0<x i) (hsum : ∑ i,x i=1)
    (hP0 : ∀ i j,0≤P i j) (hP1 : ∀ i j,P i j≤1)
    (hsym : ∀ i j,P i j=P j i) (hdiag : ∀ i,P i i=1)
    (hstat : ∀ i,(∑ j,(P i j:ℝ)*(x j:ℝ)*Real.sin (θ i-θ j))=0)
    (i0 : Fin n)
    (hpos : ∀ y : Phase n,y i0=0 → 0<(∑ i,(y i)^2) →
      0<quotient (fun i => (x i:ℝ)) (fun i j => (P i j:ℝ)) θ y)
    (hcoef : ∀ i,0<coefficient (fun i => (x i:ℝ)) (fun i j => (P i j:ℝ)) θ i)
    (hns : ¬Synchronous θ) (τ : ℝ)
    (hτ : ∀ i,τ<∑ j,(P i j:ℝ)*(x j:ℝ)) :
    ∃ N : ℕ, 2 ≤ N ∧ ∃ G : Graph N, τ ≤ connectivity G ∧ StrictWitness G := by
  apply strict_of_rational_template x (crossDensity P) θ
    hx hsum (crossDensity_nonneg P hP0) (crossDensity_le_one P hP1)
    (crossDensity_symm P hsym) (crossDensity_diag P) ?_ i0 ?_ ?_ hns τ ?_
  · intro i
    rw [cross_stationarity]
    exact hstat i
  · intro y hy hn
    rw [cross_quotient]
    exact hpos y hy hn
  · intro i
    rw [cross_coefficient]
    exact hcoef i
  · intro i
    rw [cross_degree x P hdiag]
    exact hτ i

end KuramotoCore.RationalTemplate

#print axioms KuramotoCore.RationalTemplate.encoded_stationary_gap
#print axioms KuramotoCore.RationalTemplate.strict_of_full_template
