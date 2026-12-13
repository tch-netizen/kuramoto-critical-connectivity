import HessianRelabeling
import CutRotation
import Mathlib.Tactic

open scoped BigOperators

namespace KuramotoCore.CliqueBlowup

variable {n m : ℕ}

abbrev Vertex (n m : ℕ) := Fin n × Fin m
def labels : Vertex n m ≃ Fin (n*m) := finProdFinEquiv

def productGraph (G : Graph n) : SimpleGraph (Vertex n m) where
  Adj x y := (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ G.Adj x.1 y.1
  symm := by
    intro x y h
    rcases h with ⟨h1,h2⟩ | h
    · exact Or.inl ⟨h1.symm, Ne.symm h2⟩
    · exact Or.inr (G.symm h)
  loopless := by
    intro x h
    rcases h with ⟨_,h⟩ | h
    · exact h rfl
    · exact G.loopless x.1 h

instance (G : Graph n) [DecidableRel G.Adj] : DecidableRel (productGraph G (m:=m)).Adj :=
  fun x y => inferInstanceAs (Decidable ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ G.Adj x.1 y.1))

def graph (G : Graph n) : Graph (n*m) := (productGraph G).comap labels.symm

instance (G : Graph n) [DecidableRel G.Adj] : DecidableRel (graph G (m:=m)).Adj :=
  fun x y => inferInstanceAs (Decidable ((productGraph G).Adj (labels.symm x) (labels.symm y)))

noncomputable def phase (θ : Phase n) : Phase (n*m) := fun x => θ (labels.symm x).1

theorem phase_notSynchronous (θ : Phase n) (hm : 0 < m) (hθ : ¬ Synchronous θ) :
    ¬ Synchronous (phase θ (m:=m)) := by
  intro h
  apply hθ
  intro i j
  simpa [phase] using h (labels (i,⟨0,hm⟩)) (labels (j,⟨0,hm⟩))

theorem product_neighborFinset (G : Graph n) [DecidableRel G.Adj] (x : Vertex n m) :
    (productGraph G).neighborFinset x =
      ((insert x.1 (G.neighborFinset x.1)).product Finset.univ).erase x := by
  ext y
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.product_eq_sprod,
    Finset.mem_product, Finset.mem_insert, Finset.mem_univ, and_true]
  change ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ G.Adj x.1 y.1) ↔
    y ≠ x ∧ (y.1 = x.1 ∨ G.Adj x.1 y.1)
  constructor
  · rintro (⟨h1,h2⟩ | h)
    · refine ⟨?_, Or.inl h1.symm⟩
      intro he
      subst y
      exact h2 rfl
    · refine ⟨?_, Or.inr h⟩
      intro he
      subst y
      exact G.loopless x.1 h
  · rintro ⟨hne, he | h⟩
    · refine Or.inl ⟨he.symm, ?_⟩
      intro h2
      exact hne (Prod.ext he h2.symm)
    · exact Or.inr h

theorem product_degree (G : Graph n) [DecidableRel G.Adj] (x : Vertex n m) :
    (productGraph G).degree x = (G.degree x.1 + 1) * m - 1 := by
  rw [SimpleGraph.degree, product_neighborFinset]
  rw [Finset.card_erase_of_mem (by simp)]
  rw [Finset.product_eq_sprod, Finset.card_product,
    Finset.card_insert_of_not_mem (by simp)]
  simp [SimpleGraph.card_neighborFinset_eq_degree]

theorem graph_degree (G : Graph n) [DecidableRel G.Adj] (v : Fin (n*m)) :
    (graph G (m:=m)).degree v = (G.degree (labels.symm v).1 + 1) * m - 1 := by
  let x : Vertex n m := labels.symm v
  let eN : (graph G).neighborSet v ≃ (productGraph G).neighborSet x :=
    { toFun := fun y => ⟨labels.symm y.val, y.property⟩
      invFun := fun y => ⟨labels y.val, by
        change (productGraph G).Adj (labels.symm v) (labels.symm (labels y.val))
        rw [Equiv.symm_apply_apply]
        exact y.property⟩
      left_inv := by intro y; apply Subtype.ext; simp
      right_inv := by intro y; apply Subtype.ext; simp }
  have he := Fintype.card_congr eN
  rw [SimpleGraph.card_neighborSet_eq_degree, SimpleGraph.card_neighborSet_eq_degree] at he
  rw [he, product_degree]

theorem graph_connectivity_regular (G : Graph n) [DecidableRel G.Adj]
    (hn : 0 < n) (hm : 0 < m) (d : ℕ) (hdeg : ∀ i, G.degree i = d) :
    connectivity (graph G (m:=m)) =
      (((d:ℝ)+1)*m-1)/((n:ℝ)*m-1) := by
  letI : NeZero (n*m) := ⟨Nat.ne_of_gt (Nat.mul_pos hn hm)⟩
  have hd : (graph G (m:=m)).minDegree = (d+1)*m-1 := by
    apply le_antisymm
    · simpa only [graph_degree, hdeg] using (graph G (m:=m)).minDegree_le_degree (0 : Fin (n*m))
    · apply (graph G (m:=m)).le_minDegree_of_forall_le_degree
      intro i
      simp only [graph_degree, hdeg, le_refl]
  have hmin : minimumDegree (graph G (m:=m)) = (graph G (m:=m)).minDegree := by
    unfold minimumDegree
    congr 1
  rw [connectivity, hmin, hd, Nat.cast_sub (Nat.mul_pos (Nat.succ_pos d) hm),
    Nat.cast_sub (Nat.mul_pos hn hm)]
  push_cast
  rfl

theorem product_stationarity (G : Graph n) [DecidableRel G.Adj] (θ : Phase n)
    (hstat : ∀ i, (∑ j, if G.Adj i j then Real.sin (θ i-θ j) else 0) = 0)
    (x : Vertex n m) :
    (∑ y : Vertex n m, if (productGraph G).Adj x y then
      Real.sin (θ x.1-θ y.1) else 0) = 0 := by
  have ht (j : Fin n) (b : Fin m) :
      (if (productGraph G).Adj x (j,b) then Real.sin (θ x.1-θ j) else 0) =
      if G.Adj x.1 j then Real.sin (θ x.1-θ j) else 0 := by
    by_cases hj : x.1 = j
    · subst j
      simp [productGraph]
    · simp [productGraph, hj]
  rw [Fintype.sum_prod_type]
  simp_rw [ht]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, hstat]
  ring

theorem phase_stationarity (G : Graph n) [DecidableRel G.Adj] (θ : Phase n)
    (hstat : ∀ i, (∑ j, if G.Adj i j then Real.sin (θ i-θ j) else 0) = 0)
    (v : Fin (n*m)) :
    (∑ w : Fin (n*m), if (graph G).Adj v w then
      Real.sin (phase θ v-phase θ w) else 0) = 0 := by
  rw [← labels.sum_comp]
  simpa [graph, phase] using product_stationarity G θ hstat (labels.symm v : Vertex n m)

#print axioms phase_notSynchronous
#print axioms graph_degree
#print axioms graph_connectivity_regular
#print axioms phase_stationarity

end KuramotoCore.CliqueBlowup
