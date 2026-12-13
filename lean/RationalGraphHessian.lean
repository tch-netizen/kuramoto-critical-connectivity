import RationalGraphDefs
import HessianRelabeling

open scoped BigOperators

namespace KuramotoCore.RationalGraph

variable {n D : ℕ}

noncomputable def physicalBlock (a : Fin n → ℕ) (K : Fin n → Fin n → ℕ)
    (hK : ∀ i j, K i j=K j i) (θ : Phase n) (u : ∀ i, Fiber a D i → ℝ)
    (i j : Fin n) : ℝ :=
  ∑ x, ∑ y, if (productGraph a D K hK).Adj ⟨i,x⟩ ⟨j,y⟩ then
    Real.cos (θ i-θ j)*(u i x-u j y)^2 else 0

theorem physicalBlock_eq (a : Fin n → ℕ) (K : Fin n → Fin n → ℕ)
    (hK : ∀ i j, K i j=K j i) (hK0 : ∀ i, K i i=0)
    (θ : Phase n) (u : ∀ i, Fiber a D i → ℝ) (i j : Fin n) :
    physicalBlock a K hK θ u i j =
      (if i=j then Biregular.pair (fun _ _ => 1) (u i) (u j) else 0)+
      Real.cos (θ i-θ j)*Biregular.pair (weight a D K i j) (u i) (u j) := by
  by_cases hij : i=j
  · subst j
    have hw (x y : Fiber a D i) : weight a D K i i x y=0 := by
      simp [weight,CyclicBiregular.expandedWeight,CyclicBiregular.weight,hK0 i]
    simp only [physicalBlock,productGraph,if_true,sub_self,Real.cos_zero,one_mul,
      Biregular.pair,hw,zero_mul,Finset.sum_const_zero,add_zero]
    apply Finset.sum_congr rfl; intro x hx
    apply Finset.sum_congr rfl; intro y hy
    by_cases hxy : x=y
    · subst y; simp
    · simp [hxy]
  · simp only [physicalBlock,productGraph,hij,if_false,zero_add,Biregular.pair,
      Finset.mul_sum,weight,CyclicBiregular.expandedWeight,CyclicBiregular.weight]
    apply Finset.sum_congr rfl; intro x hx
    apply Finset.sum_congr rfl; intro y hy
    split_ifs <;> ring

theorem hessian_blocks (a : Fin n → ℕ) (K : Fin n → Fin n → ℕ)
    (hK : ∀ i j, K i j=K j i) (θ : Phase n) (v : Phase (size a D)) :
    hessianForm (graph a D K hK) (phase a D θ) v =
      (1/2:ℝ)*∑ i, ∑ j, physicalBlock a K hK θ (fun i x => v (labels a D ⟨i,x⟩)) i j := by
  change hessianForm ((productGraph a D K hK).comap (labels a D).symm) (phase a D θ) v = _
  rw [hessian_comap_equiv]
  simp only [phase,Equiv.symm_apply_apply]
  congr 1
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl; intro i hi
  have hiSum (x : Fiber a D i) :
      (∑ y : Vertex a D, if (productGraph a D K hK).Adj ⟨i,x⟩ y then
        Real.cos (θ i-θ y.1)*(v (labels a D ⟨i,x⟩)-v (labels a D y))^2 else 0) =
      ∑ j, ∑ y : Fiber a D j, if (productGraph a D K hK).Adj ⟨i,x⟩ ⟨j,y⟩ then
        Real.cos (θ i-θ j)*(v (labels a D ⟨i,x⟩)-v (labels a D ⟨j,y⟩))^2 else 0 := by
    rw [Fintype.sum_sigma]
  simp_rw [hiSum]
  rw [Finset.sum_comm]
  rfl

theorem graph_hessian (a : Fin n → ℕ) (K : Fin n → Fin n → ℕ)
    (hK : ∀ i j, K i j=K j i) (hK0 : ∀ i, K i i=0)
    (θ : Phase n) (v : Phase (size a D)) :
    hessianForm (graph a D K hK) (phase a D θ) v =
      Biregular.fiberForm (weight a D K) (fun i j => Real.cos (θ i-θ j))
        (fun i x => v (labels a D ⟨i,x⟩)) := by
  rw [hessian_blocks]
  simp_rw [physicalBlock_eq a K hK hK0,Finset.sum_add_distrib]
  unfold Biregular.fiberForm
  simp only [Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

end KuramotoCore.RationalGraph

#print axioms KuramotoCore.RationalGraph.graph_hessian
