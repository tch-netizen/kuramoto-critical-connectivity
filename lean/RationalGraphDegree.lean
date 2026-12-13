import RationalGraphDefs

open scoped BigOperators

namespace KuramotoCore.RationalGraph

theorem unequal_sum_real {V : Type*} [Fintype V] [DecidableEq V] (x : V) :
    (∑ y : V, if x≠y then (1:ℝ) else 0)=(Fintype.card V:ℝ)-1 := by
  have h : Fintype.card {y : V // y≠x}=Fintype.card V-1 := by
    simp only [ne_eq,Fintype.card_subtype_compl,Fintype.card_subtype_eq]
  rw [Fintype.card_subtype,Finset.card_filter] at h
  have hn : (∑ y : V, if x≠y then (1:ℕ) else 0)=Fintype.card V-1 := by
    simpa only [ne_comm] using h
  have hp : 1≤Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  have hr := congrArg (fun z : ℕ => (z:ℝ)) hn
  dsimp only at hr
  rw [Nat.cast_sub hp,Nat.cast_one] at hr
  simpa only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using hr

variable {n D : ℕ}

noncomputable def rowCount (a : Fin n→ℕ) (K : Fin n→Fin n→ℕ)
    (hK : ∀ i j, K i j=K j i) (x : Vertex a D) (j : Fin n) : ℝ :=
  ∑ b : Fiber a D j, if (productGraph a D K hK).Adj x ⟨j,b⟩ then 1 else 0

theorem rowCount_eq [NeZero D] (a : Fin n→ℕ) (K : Fin n→Fin n→ℕ)
    (hK : ∀ i j, K i j=K j i) (hKD : ∀ i j, K i j≤D) (hdiag : ∀ i, K i i=0)
    (x : Vertex a D) (j : Fin n) :
    rowCount a K hK x j=(if x.1=j then (a x.1:ℝ)*(D:ℝ)-1 else 0)+(a j:ℝ)*(K x.1 j:ℝ) := by
  rcases x with ⟨i,r⟩
  by_cases hij : i=j
  · subst j
    simpa [rowCount,productGraph,hdiag,Fiber] using unequal_sum_real r
  · simpa [rowCount,productGraph,hij,CyclicBiregular.expandedWeight,CyclicBiregular.weight] using
      CyclicBiregular.expandedWeight_row (a:=a i) (b:=a j) (hKD i j) r

theorem product_degree_real [NeZero D] (a : Fin n→ℕ) (K : Fin n→Fin n→ℕ)
    (hK : ∀ i j, K i j=K j i) (hKD : ∀ i j, K i j≤D) (hdiag : ∀ i, K i i=0)
    (x : Vertex a D) :
    ((productGraph a D K hK).degree x:ℝ)+1=
      (a x.1:ℝ)*(D:ℝ)+∑ j, (a j:ℝ)*(K x.1 j:ℝ) := by
  have hs : ((productGraph a D K hK).degree x:ℝ)=∑ j, rowCount a K hK x j := by
    rw [SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter,Finset.card_filter]
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    rw [Fintype.sum_sigma]
    rfl
  rw [hs]
  simp_rw [rowCount_eq a K hK hKD hdiag]
  rw [Finset.sum_add_distrib]
  simp
  ring

theorem graph_degree_real [NeZero D] (a : Fin n→ℕ) (K : Fin n→Fin n→ℕ)
    (hK : ∀ i j, K i j=K j i) (hKD : ∀ i j, K i j≤D) (hdiag : ∀ i, K i i=0)
    (v : Fin (size a D)) :
    ((graph a D K hK).degree v:ℝ)+1=
      (a ((labels a D).symm v).1:ℝ)*(D:ℝ)+
        ∑ j, (a j:ℝ)*(K ((labels a D).symm v).1 j:ℝ) := by
  classical
  let x : Vertex a D := (labels a D).symm v
  let eN : (graph a D K hK).neighborSet v ≃ (productGraph a D K hK).neighborSet x :=
    { toFun := fun y => ⟨(labels a D).symm y.val,y.property⟩
      invFun := fun y => ⟨labels a D y.val,by
        change (productGraph a D K hK).Adj ((labels a D).symm v)
          ((labels a D).symm (labels a D y.val))
        rw [Equiv.symm_apply_apply]
        exact y.property⟩
      left_inv := by intro y; apply Subtype.ext; simp
      right_inv := by intro y; apply Subtype.ext; simp }
  have he := Fintype.card_congr eN
  rw [SimpleGraph.card_neighborSet_eq_degree,SimpleGraph.card_neighborSet_eq_degree] at he
  rw [he]
  exact product_degree_real a K hK hKD hdiag x

end KuramotoCore.RationalGraph

#print axioms KuramotoCore.RationalGraph.graph_degree_real
