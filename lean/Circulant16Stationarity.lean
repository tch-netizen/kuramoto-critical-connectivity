import Circulant16Defs
import SixteenTrig

open scoped BigOperators

namespace KuramotoCore.Circulant16

theorem product_stationarity (x : Vertex) :
    (∑ y : Vertex, if productGraph.Adj x y then
      Real.sin (phaseP x - phaseP y) else 0) = 0 := by
  classical
  rw [← Equiv.sum_comp (Equiv.addRight x)]
  simp only [Equiv.coe_addRight, productGraph, add_sub_cancel_right]
  have hs (d : Vertex) : Real.sin (phaseP x - phaseP (d + x)) = sin16 (-d.1) := by
    change Real.sin (angle16 x.1 - angle16 (d.1 + x.1)) = sin16 (-d.1)
    rw [sin_angle16_sub]
    congr 1
    abel
  simp_rw [hs]
  let f := fun d : Vertex => if connection d then sin16 (-d.1) else (0 : ℝ)
  have hf (d : Vertex) : f (-d) = -f d := by
    dsimp [f]
    by_cases h : connection d
    · have hn := (connection_neg d).mpr h
      simp [h, hn, sin16_neg]
    · have hn : ¬connection (-d) := by simpa only [connection_neg] using h
      simp [h, hn]
  have he : (∑ d : Vertex, f d) = -(∑ d : Vertex, f d) := by
    calc
      (∑ d : Vertex, f d) = ∑ d : Vertex, f (-d) :=
        (Equiv.sum_comp (Equiv.neg Vertex) f).symm
      _ = -(∑ d : Vertex, f d) := by simp only [hf, Finset.sum_neg_distrib]
  change (∑ d : Vertex, f d) = 0
  linarith

theorem graph_stationarity (i : Fin 160) :
    (∑ j : Fin 160, if graph.Adj i j then Real.sin (phase i - phase j) else 0) = 0 := by
  rw [← labels.sum_comp]
  simpa [graph, phase] using product_stationarity (labels.symm i)

#print axioms product_stationarity
#print axioms graph_stationarity

end KuramotoCore.Circulant16
