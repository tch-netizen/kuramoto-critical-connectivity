import RationalTemplateGraph
import RationalEncoding
import CriticalThreshold

open scoped BigOperators

namespace KuramotoCore.RationalTemplate

/-- Every strictly stable rational template with a positive fiber margin realizes
an actual finite nonsynchronous local minimum below its closed-degree minimum. -/
theorem nonsynchronousLocalMinimumExists_of_rational_template {n : ℕ}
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
    NonsynchronousLocalMinimumExists τ := by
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
  have hlocal : IsLocalMinimum G φ := encoded_localMinimum b hb K hK hK0 hKD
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
  exact ⟨N,hN2,G,hratio.trans hconn,φ,hlocal,hnonsync⟩

end KuramotoCore.RationalTemplate

#print axioms KuramotoCore.RationalTemplate.nonsynchronousLocalMinimumExists_of_rational_template
