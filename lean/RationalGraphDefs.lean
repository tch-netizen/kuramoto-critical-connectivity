import CyclicBiregular

open scoped BigOperators

namespace KuramotoCore.RationalGraph

variable {n D : ℕ}

abbrev Fiber (a : Fin n → ℕ) (D : ℕ) (i : Fin n) := Fin (a i) × Fin D
abbrev Vertex (a : Fin n → ℕ) (D : ℕ) := (i : Fin n) × Fiber a D i

def size (a : Fin n → ℕ) (D : ℕ) : ℕ := (∑ i, a i)*D

theorem card_vertex (a : Fin n → ℕ) (D : ℕ) : Fintype.card (Vertex a D)=size a D := by
  simp [Vertex,Fiber,size,Fintype.card_sigma,Finset.sum_mul]

noncomputable def labels (a : Fin n → ℕ) (D : ℕ) : Vertex a D ≃ Fin (size a D) :=
  (Fintype.equivFin _).trans (finCongr (card_vertex a D))

def productGraph (a : Fin n → ℕ) (D : ℕ) (K : Fin n → Fin n → ℕ)
    (hK : ∀ i j, K i j=K j i) : SimpleGraph (Vertex a D) where
  Adj x y := if x.1=y.1 then x≠y else (x.2.2+y.2.2).val<K x.1 y.1
  symm := by
    intro x y h
    by_cases hi : x.1=y.1
    · rw [if_pos hi] at h
      rw [if_pos hi.symm]
      exact Ne.symm h
    · rw [if_neg hi] at h
      rw [if_neg (Ne.symm hi),hK y.1 x.1,add_comm]
      exact h
  loopless := by intro x; simp

instance (a : Fin n → ℕ) (D : ℕ) (K : Fin n → Fin n → ℕ)
    (hK : ∀ i j, K i j=K j i) : DecidableRel (productGraph a D K hK).Adj :=
  fun x y => inferInstanceAs (Decidable (if x.1=y.1 then x≠y else (x.2.2+y.2.2).val<K x.1 y.1))

noncomputable def graph (a : Fin n → ℕ) (D : ℕ) (K : Fin n → Fin n → ℕ)
    (hK : ∀ i j, K i j=K j i) : Graph (size a D) :=
  (productGraph a D K hK).comap (labels a D).symm

noncomputable instance (a : Fin n → ℕ) (D : ℕ) (K : Fin n → Fin n → ℕ)
    (hK : ∀ i j, K i j=K j i) : DecidableRel (graph a D K hK).Adj :=
  fun _ _ => Classical.propDecidable _

noncomputable def phase (a : Fin n → ℕ) (D : ℕ) (θ : Fin n → ℝ) : Phase (size a D) :=
  fun z => θ ((labels a D).symm z).1

def weight (a : Fin n → ℕ) (D : ℕ) (K : Fin n → Fin n → ℕ)
    (i j : Fin n) (x : Fiber a D i) (y : Fiber a D j) : ℝ :=
  CyclicBiregular.expandedWeight (K i j) x y

theorem weight_nonneg (a : Fin n → ℕ) (K : Fin n → Fin n → ℕ)
    (i j : Fin n) (x : Fiber a D i) (y : Fiber a D j) : 0≤weight a D K i j x y :=
  CyclicBiregular.weight_nonneg _ _ _

theorem weight_row [NeZero D] (a : Fin n → ℕ) (K : Fin n → Fin n → ℕ)
    (hKD : ∀ i j, K i j≤D) (i j : Fin n) (x : Fiber a D i) :
    (∑ y, weight a D K i j x y)=((K i j:ℝ)/(D:ℝ))*(Fintype.card (Fiber a D j):ℝ) :=
  CyclicBiregular.expandedWeight_row_ratio (hKD i j) x

theorem weight_col [NeZero D] (a : Fin n → ℕ) (K : Fin n → Fin n → ℕ)
    (hKD : ∀ i j, K i j≤D) (i j : Fin n) (y : Fiber a D j) :
    (∑ x, weight a D K i j x y)=((K i j:ℝ)/(D:ℝ))*(Fintype.card (Fiber a D i):ℝ) :=
  CyclicBiregular.expandedWeight_col_ratio (hKD i j) y

theorem phase_notSynchronous (a : Fin n → ℕ) (ha : ∀ i, 0<a i)
    (hD : 0<D) (θ : Phase n) (hθ : ¬Synchronous θ) : ¬Synchronous (phase a D θ) := by
  intro h
  apply hθ
  intro i j
  simpa [phase] using h
    (labels a D ⟨i,⟨⟨0,ha i⟩,⟨0,hD⟩⟩⟩) (labels a D ⟨j,⟨⟨0,ha j⟩,⟨0,hD⟩⟩⟩)

theorem product_stationarity [NeZero D] (a : Fin n → ℕ) (K : Fin n → Fin n → ℕ)
    (hK : ∀ i j, K i j=K j i) (hKD : ∀ i j, K i j≤D) (θ : Phase n)
    (hstat : ∀ i, (∑ j, ((K i j:ℝ)/(D:ℝ))*(Fintype.card (Fiber a D j):ℝ)*
      Real.sin (θ i-θ j))=0) (x : Vertex a D) :
    (∑ y, if (productGraph a D K hK).Adj x y then Real.sin (θ x.1-θ y.1) else 0)=0 := by
  have ht (j : Fin n) (b : Fiber a D j) :
      (if (productGraph a D K hK).Adj x ⟨j,b⟩ then Real.sin (θ x.1-θ j) else 0) =
      weight a D K x.1 j x.2 b*Real.sin (θ x.1-θ j) := by
    by_cases hi : x.1=j
    · simp [hi,productGraph]
    · simp only [productGraph,hi,if_false,weight,CyclicBiregular.expandedWeight,CyclicBiregular.weight]
      split_ifs <;> ring
  rw [Fintype.sum_sigma]
  simp_rw [ht,← Finset.sum_mul,weight_row a K hKD]
  exact hstat x.1

theorem graph_stationarity [NeZero D] (a : Fin n → ℕ) (K : Fin n → Fin n → ℕ)
    (hK : ∀ i j, K i j=K j i) (hKD : ∀ i j, K i j≤D) (θ : Phase n)
    (hstat : ∀ i, (∑ j, ((K i j:ℝ)/(D:ℝ))*(Fintype.card (Fiber a D j):ℝ)*
      Real.sin (θ i-θ j))=0) (z : Fin (size a D)) :
    (∑ y, if (graph a D K hK).Adj z y then
      Real.sin (phase a D θ z-phase a D θ y) else 0)=0 := by
  rw [← (labels a D).sum_comp]
  simpa [graph,phase] using product_stationarity a K hK hKD θ hstat ((labels a D).symm z)

end KuramotoCore.RationalGraph

#print axioms KuramotoCore.RationalGraph.graph_stationarity
#print axioms KuramotoCore.RationalGraph.phase_notSynchronous
