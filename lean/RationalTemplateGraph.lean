import RationalTemplateGap
import RationalGraphMinimum
import RationalGraphDegree

open scoped BigOperators

namespace KuramotoCore.RationalTemplate

variable {n D : ℕ}

theorem encoded_localMinimum [NeZero D]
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
    IsLocalMinimum (RationalGraph.graph a D K hK) (RationalGraph.phase a D θ) := by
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
  apply RationalGraph.phase_isLocalMinimum_of_fiber_gap a K hK hK0 hKD θ
    ?_ i0 b0 κ hκ hgap
  intro i
  calc
    _ = N*∑ j,ρ i j*x j*Real.sin (θ i-θ j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [← hr,hcard]
      ring
    _ = 0 := by rw [hstat,mul_zero]

theorem encoded_degree_closed [NeZero D]
    (a : Fin n → ℕ) (K : Fin n → Fin n → ℕ)
    (hK : ∀ i j,K i j=K j i) (hK0 : ∀ i,K i i=0) (hKD : ∀ i j,K i j≤D)
    (x : Phase n) (ρ : Fin n → Fin n → ℝ)
    (hr : ∀ i j,ρ i j=(K i j:ℝ)/(D:ℝ))
    (N : ℝ) (hcard : ∀ i,(Fintype.card (RationalGraph.Fiber a D i):ℝ)=N*x i)
    (v : Fin (RationalGraph.size a D)) :
    ((RationalGraph.graph a D K hK).degree v:ℝ)+1=
      N*(x ((RationalGraph.labels a D).symm v).1+
        ∑ j,ρ ((RationalGraph.labels a D).symm v).1 j*x j) := by
  let i := ((RationalGraph.labels a D).symm v).1
  have hc (j : Fin n) : (a j:ℝ)*(D:ℝ)=N*x j := by
    simpa only [RationalGraph.Fiber,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] using hcard j
  have hk (j : Fin n) : (K i j:ℝ)=ρ i j*(D:ℝ) := by
    rw [hr]
    symm
    exact div_mul_cancel₀ (K i j:ℝ) (by exact_mod_cast NeZero.ne D)
  have ht (j : Fin n) : (a j:ℝ)*(K i j:ℝ)=N*(ρ i j*x j) := by
    rw [hk]
    calc
      _ = ρ i j*((a j:ℝ)*(D:ℝ)) := by ring
      _ = _ := by rw [hc]; ring
  have h := RationalGraph.graph_degree_real a K hK hKD hK0 v
  change ((RationalGraph.graph a D K hK).degree v:ℝ)+1=
    (a i:ℝ)*(D:ℝ)+∑ j,(a j:ℝ)*(K i j:ℝ) at h
  rw [hc] at h
  simp_rw [ht] at h
  change ((RationalGraph.graph a D K hK).degree v:ℝ)+1=N*(x i+∑ j,ρ i j*x j)
  rw [h]
  simp only [mul_add,Finset.mul_sum]

end KuramotoCore.RationalTemplate

#print axioms KuramotoCore.RationalTemplate.encoded_localMinimum
#print axioms KuramotoCore.RationalTemplate.encoded_degree_closed
