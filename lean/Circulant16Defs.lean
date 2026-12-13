import HessianRelabeling
import Relabeling

open scoped BigOperators

namespace KuramotoCore.Circulant16

abbrev Vertex := Fin 16 × Fin 10

def labels : Vertex ≃ Fin 160 := finProdFinEquiv

def fullSteps : Finset (Fin 16) := {1, 2, 3, 4, 12, 13, 14, 15}
def boundarySteps : Finset (Fin 16) := {5, 11}

def connection (d : Vertex) : Prop :=
  (d.1 = 0 ∧ d.2 ≠ 0) ∨ d.1 ∈ fullSteps ∨ (d.1 ∈ boundarySteps ∧ d.2 ≠ 0)

instance : DecidablePred connection := fun _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _))

theorem connection_neg (d : Vertex) : connection (-d) ↔ connection d := by
  have hfull (a : Fin 16) : -a ∈ fullSteps ↔ a ∈ fullSteps := by
    fin_cases a <;> decide
  have hboundary (a : Fin 16) : -a ∈ boundarySteps ↔ a ∈ boundarySteps := by
    fin_cases a <;> decide
  simp only [connection, Prod.fst_neg, Prod.snd_neg, ne_eq, neg_eq_zero, hfull, hboundary]

def productGraph : SimpleGraph Vertex where
  Adj x y := connection (y - x)
  symm := by
    intro x y h
    rw [← neg_sub y x]
    exact (connection_neg _).mpr h
  loopless := by
    intro x
    change ¬connection (x - x)
    simp [connection, fullSteps, boundarySteps]

instance : DecidableRel productGraph.Adj := fun _ _ => inferInstanceAs (Decidable (connection _))

def graph : Graph 160 := productGraph.comap labels.symm

instance : DecidableRel graph.Adj := fun _ _ => inferInstanceAs (Decidable (productGraph.Adj _ _))

noncomputable def phaseP (x : Vertex) : ℝ := Real.pi / 8 * (x.1.val : ℝ)
noncomputable def phase : Phase 160 := fun x => phaseP (labels.symm x)

theorem product_adj_iff (a c : Fin 16) (b d : Fin 10) :
    productGraph.Adj (a, b) (c, d) ↔
      (a = c ∧ b ≠ d) ∨ c - a ∈ fullSteps ∨ (c - a ∈ boundarySteps ∧ b ≠ d) := by
  simp only [productGraph, connection, Prod.fst_sub, Prod.snd_sub, ne_eq, sub_eq_zero,
    eq_comm]

def neighbor_equiv_connection (x : Vertex) : productGraph.neighborSet x ≃ {d : Vertex // connection d} where
  toFun y := ⟨y.val - x, y.property⟩
  invFun d := ⟨d.val + x, by
    change connection (d.val + x - x)
    simpa using d.property⟩
  left_inv := by
    intro y
    apply Subtype.ext
    simp
  right_inv := by
    intro d
    apply Subtype.ext
    simp

theorem connection_card : Fintype.card {d : Vertex // connection d} = 107 := by decide

theorem product_degree (x : Vertex) : productGraph.degree x = 107 := by
  have he := Fintype.card_congr (neighbor_equiv_connection x)
  rw [SimpleGraph.card_neighborSet_eq_degree, connection_card] at he
  exact he

theorem graph_degree (v : Fin 160) : graph.degree v = 107 := by
  let x : Vertex := labels.symm v
  let eN : graph.neighborSet v ≃ productGraph.neighborSet x :=
    { toFun := fun y => ⟨labels.symm y.val, y.property⟩
      invFun := fun y => ⟨labels y.val, by
        change productGraph.Adj (labels.symm v) (labels.symm (labels y.val))
        rw [Equiv.symm_apply_apply]
        exact y.property⟩
      left_inv := by intro y; apply Subtype.ext; simp
      right_inv := by intro y; apply Subtype.ext; simp }
  have he := Fintype.card_congr eN
  rw [SimpleGraph.card_neighborSet_eq_degree, SimpleGraph.card_neighborSet_eq_degree] at he
  rw [he, product_degree]

theorem graph_connectivity : connectivity graph = (107 / 159 : ℝ) := by
  have hd : graph.minDegree = 107 := by
    apply le_antisymm
    · simpa only [graph_degree] using graph.minDegree_le_degree (0 : Fin 160)
    · exact graph.le_minDegree_of_forall_le_degree 107 (fun i => (graph_degree i).ge)
  have hm : minimumDegree graph = graph.minDegree := by
    unfold minimumDegree
    congr 1
  rw [connectivity, hm, hd]
  norm_num

theorem graph_connectivity_gt_067 : (67 / 100 : ℝ) < connectivity graph := by
  rw [graph_connectivity]
  norm_num

theorem phase_notSynchronous : ¬ Synchronous phase := by
  intro h
  obtain ⟨k, hk⟩ := h (labels (1, 0)) (labels (0, 0))
  norm_num [phase, phaseP] at hk
  have hkr : (k : ℝ) = (1 / 16 : ℝ) := by
    apply mul_left_cancel₀ (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
    nlinarith [hk]
  have hk0 : (0 : ℤ) < k := by
    exact_mod_cast (show (0 : ℝ) < (k : ℝ) by rw [hkr]; norm_num)
  have hk1 : k < (1 : ℤ) := by
    exact_mod_cast (show (k : ℝ) < (1 : ℝ) by rw [hkr]; norm_num)
  omega

theorem hessian_product (v : Phase 160) :
    hessianForm graph phase v = (1 / 2 : ℝ) * ∑ x : Vertex, ∑ y : Vertex,
      if productGraph.Adj x y then
        Real.cos (phaseP x - phaseP y) * (v (labels x) - v (labels y))^2 else 0 := by
  rw [graph, hessian_comap_equiv]
  simp [phase]

#print axioms graph_degree
#print axioms graph_connectivity
#print axioms graph_connectivity_gt_067
#print axioms phase_notSynchronous
#print axioms hessian_product

end KuramotoCore.Circulant16
