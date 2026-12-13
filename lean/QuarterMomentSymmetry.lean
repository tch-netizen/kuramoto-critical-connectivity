import QuarterMomentSDP

open scoped BigOperators

namespace KuramotoCore.QuarterKernel

def rotate4 (f : Fin 4→ℝ) : Fin 4→ℝ := ![f 1,f 2,f 3,f 0]
def reflect4 (f : Fin 4→ℝ) : Fin 4→ℝ := ![f 0,f 3,f 2,f 1]
def reflectEdges (f : Fin 4→ℝ) : Fin 4→ℝ := ![f 3,f 2,f 1,f 0]
def reflectEdgeIndex : Fin 4→Fin 4 := ![3,2,1,0]

theorem MomentFeasible.rotate (X lo hi t z C : Fin 4→ℝ) (ω : ℝ)
    (hf : MomentFeasible X lo hi t z C ω) :
    MomentFeasible (rotate4 X) (rotate4 lo) (rotate4 hi)
      (rotate4 t) (rotate4 z) (rotate4 C) ω := by
  obtain ⟨ht,hl,hu,hn,hc,hq,hs⟩ := hf
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i
    · simpa [rotate4] using ht 1
    · simpa [rotate4] using ht 2
    · simpa [rotate4] using ht 3
    · simpa [rotate4] using ht 0
  · intro i
    fin_cases i
    · simpa [rotate4] using hl 1
    · simpa [rotate4] using hl 2
    · simpa [rotate4] using hl 3
    · simpa [rotate4] using hl 0
  · intro i
    fin_cases i
    · simpa [rotate4] using hu 1
    · simpa [rotate4] using hu 2
    · simpa [rotate4] using hu 3
    · simpa [rotate4] using hu 0
  · have he : (∑ i,rotate4 X i*rotate4 t i)=(∑ i,X i*t i) := by
      simp [rotate4,Fin.sum_univ_succ]
      ring
    rw [he,hn]
  · intro e y
    fin_cases e
    · simpa [rotate4,covarianceQuad,edgeLeft,edgeRight] using hc 1 y
    · simpa [rotate4,covarianceQuad,edgeLeft,edgeRight] using hc 2 y
    · simpa [rotate4,covarianceQuad,edgeLeft,edgeRight] using hc 3 y
    · simpa [rotate4,covarianceQuad,edgeLeft,edgeRight] using hc 0 y
  · intro y
    have he : responseQuad (rotate4 X) (rotate4 t)
        (cosineMoment (rotate4 z) (rotate4 C)) ω y =
        responseQuad X t (sineMoment z C) ω ![y 0,y 4,y 1,y 2,y 3] := by
      norm_num [responseQuad,cosineMoment,sineMoment,rotate4,Fin.sum_univ_succ,Fin.succ]
      simp [Fin.succ]
      ring
    rw [he]
    exact hs _
  · intro y
    have he : responseQuad (rotate4 X) (rotate4 t)
        (sineMoment (rotate4 z) (rotate4 C)) ω y =
        responseQuad X t (cosineMoment z C) ω ![-y 0,y 4,y 1,y 2,y 3] := by
      norm_num [responseQuad,cosineMoment,sineMoment,rotate4,Fin.sum_univ_succ,Fin.succ]
      simp [Fin.succ]
      ring
    rw [he]
    exact hq _

theorem MomentFeasible.reflect (X lo hi t z C : Fin 4→ℝ) (ω : ℝ)
    (hf : MomentFeasible X lo hi t z C ω) :
    MomentFeasible (reflect4 X) (reflect4 lo) (reflect4 hi)
      (reflect4 t) (reflect4 z) (reflectEdges C) ω := by
  obtain ⟨ht,hl,hu,hn,hc,hq,hs⟩ := hf
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i
    · simpa [reflect4] using ht 0
    · simpa [reflect4] using ht 3
    · simpa [reflect4] using ht 2
    · simpa [reflect4] using ht 1
  · intro i
    fin_cases i
    · simpa [reflect4] using hl 0
    · simpa [reflect4] using hl 3
    · simpa [reflect4] using hl 2
    · simpa [reflect4] using hl 1
  · intro i
    fin_cases i
    · simpa [reflect4] using hu 0
    · simpa [reflect4] using hu 3
    · simpa [reflect4] using hu 2
    · simpa [reflect4] using hu 1
  · have he : (∑ i,reflect4 X i*reflect4 t i)=(∑ i,X i*t i) := by
      simp [reflect4,Fin.sum_univ_succ]
      ring
    rw [he,hn]
  · intro e y
    have he : covarianceQuad (reflect4 X) (reflect4 t) (reflect4 z)
        (reflectEdges C) e y = covarianceQuad X t z C (reflectEdgeIndex e) ![y 1,y 0] := by
      fin_cases e <;> simp [reflect4,reflectEdges,reflectEdgeIndex,covarianceQuad,edgeLeft,edgeRight]
        <;> ring
    rw [he]
    exact hc _ _
  · intro y
    have he : responseQuad (reflect4 X) (reflect4 t)
        (cosineMoment (reflect4 z) (reflectEdges C)) ω y =
        responseQuad X t (cosineMoment z C) ω ![-y 0,y 1,y 4,y 3,y 2] := by
      norm_num [responseQuad,cosineMoment,sineMoment,reflect4,reflectEdges,Fin.sum_univ_succ,Fin.succ]
      simp [Fin.succ]
      ring
    rw [he]
    exact hq _
  · intro y
    have he : responseQuad (reflect4 X) (reflect4 t)
        (sineMoment (reflect4 z) (reflectEdges C)) ω y =
        responseQuad X t (sineMoment z C) ω ![y 0,y 1,y 4,y 3,y 2] := by
      norm_num [responseQuad,cosineMoment,sineMoment,reflect4,reflectEdges,Fin.sum_univ_succ,Fin.succ]
      simp [Fin.succ]
      ring
    rw [he]
    exact hs _

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.MomentFeasible.rotate
#print axioms KuramotoCore.QuarterKernel.MomentFeasible.reflect
