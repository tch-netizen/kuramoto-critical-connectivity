import TangentPhysical
import WeakTangentPhysicalCross
import WeakTangentPhysicalInternal
import WeakTangentPhysicalOpposite
import WeakTangentPhysicalFull
import TinyMainLabelBounds

open scoped BigOperators
noncomputable section
namespace KuramotoCore.QuarterKernel.WeakTangent
open Round12.TinyTrial Round12.Projective

variable {n : ℕ}

theorem trial_axes (p : Fin 4) :
    QuarterSupport.pairCos p p=1 ∧ QuarterSupport.pairSin p p=0 ∧
    QuarterSupport.pairCos p (p+1)=0 ∧ QuarterSupport.pairSin p (p+1)= -1 ∧
    QuarterSupport.pairCos p (p+2)= -1 ∧ QuarterSupport.pairSin p (p+2)=0 := by
  fin_cases p <;> norm_num [QuarterSupport.pairSin,QuarterSupport.pairCos,
    QuarterSupport.quarterSin,QuarterSupport.quarterCos,Fin.add_def]
  exact ⟨rfl,rfl⟩

theorem pairValue_internal (G : Graph n) (θ : Phase n) (α : ℝ) (j : Fin n→Fin 4)
    (m : Fin n→ℤ) (t : Phase n)
    (hθ : ∀i,θ i=α+QuarterSupport.angle (j i)+t i+(2*Real.pi)*(m i : ℝ))
    (X : Fin 4→ℝ) (hs : shift X≤1/10^30)
    (b : ℝ) (hb : 0≤b) (hb1 : b≤1/10^30) (p : Fin 4) (i v : Fin n)
    (hi : j i=p) (hv : j v=p) (hx : |t i|≤b) (hy : |t v|≤b) :
    pairValue G θ X j t i v≤
      (a p+720*shift X*b)*(t i-t v)^2+600*((t i)^4+(t v)^4) := by
  obtain ⟨hc,hsin⟩ := pair_trig_of_lifts θ α j m t hθ i v
  obtain ⟨h1,h2,_⟩ := trial_axes p
  unfold pairValue
  rw [hc,hsin,hi,hv,h1,h2]
  simp only [one_mul,zero_mul,sub_zero,zero_add]
  refine le_trans (mul_le_mul_of_nonneg_left (internal_le X hs p b _ _ hb1 hx hy)
    (closedEdge_nonneg G i v)) ?_
  have ha : 0≤a p := by linarith only [(a_bound p).1]
  have hX := shift_nonneg X
  exact mul_le_of_le_one_left (by positivity) (closedEdge_le_one G i v)

theorem pairValue_opposite (G : Graph n) (θ : Phase n) (α : ℝ) (j : Fin n→Fin 4)
    (m : Fin n→ℤ) (t : Phase n)
    (hθ : ∀i,θ i=α+QuarterSupport.angle (j i)+t i+(2*Real.pi)*(m i : ℝ))
    (X : Fin 4→ℝ) (hs : shift X≤1/10^30)
    (b : ℝ) (_hb : 0≤b) (hb1 : b≤1/10^30) (p : Fin 4) (i v : Fin n)
    (hi : j i=p) (hv : j v=p+2) (hx : |t i|≤b) (hy : |t v|≤b) :
    pairValue G θ X j t i v≤ -2*closedEdge G i v := by
  obtain ⟨hc,hsin⟩ := pair_trig_of_lifts θ α j m t hθ i v
  obtain ⟨_,_,_,_,h1,h2⟩ := trial_axes p
  unfold pairValue
  rw [hc,hsin,hi,hv,h1,h2]
  simp only [neg_one_mul,zero_mul,sub_zero,zero_add,neg_mul]
  have hh := mul_le_mul_of_nonneg_left (opposite_le X hs p b _ _ hb1 hx hy) (closedEdge_nonneg G i v)
  linarith only [hh]

theorem pairValue_next (G : Graph n) (θ : Phase n) (α : ℝ) (j : Fin n→Fin 4)
    (m : Fin n→ℤ) (t : Phase n)
    (hθ : ∀i,θ i=α+QuarterSupport.angle (j i)+t i+(2*Real.pi)*(m i : ℝ))
    (X : Fin 4→ℝ) (hs : shift X≤1/10^30)
    (b : ℝ) (_hb : 0≤b) (hb1 : b≤1/10^30) (p : Fin 4) (i v : Fin n)
    (hi : j i=p) (hv : j v=p+1) (hx : |t i|≤b) (hy : |t v|≤b) :
    pairValue G θ X j t i v≤
      edgePoly X p (t i) (t v)+
      (1-closedEdge G i v)*(price X p*(t i)^2+price X (p+1)*(t v)^2)-
      1/10*((1-closedEdge G i v)*missingDebt p (t i) (t v))+
      130000*(shift X)^2*((t i)^2+(t v)^2)+161000*((t i)^4+(t v)^4) := by
  obtain ⟨hc,hsin⟩ := pair_trig_of_lifts θ α j m t hθ i v
  obtain ⟨_,_,h1,h2,_⟩ := trial_axes p
  unfold pairValue
  rw [hc,hsin,hi,hv,h1,h2]
  simp only [zero_mul,neg_one_mul,zero_sub,neg_neg,add_zero]
  have he := closedEdge_nonneg G i v
  have hm := sub_nonneg.mpr (closedEdge_le_one G i v)
  have ht := mul_le_mul_of_nonneg_left (cross_le X hs p b _ _ hb1 hx hy) he
  have hd := mul_le_mul_of_nonneg_left (missing_edge_le X hs p b _ _ hb1 hx hy) hm
  have hw : 0≤(t i)^4+(t v)^4 := by positivity
  have hu : 0≤(shift X)^2*((t i)^2+(t v)^2) := by positivity
  linarith only [ht,hd,mul_nonneg he hu,mul_nonneg he hw,mul_nonneg hm hw]

end KuramotoCore.QuarterKernel.WeakTangent
end

#print axioms KuramotoCore.QuarterKernel.WeakTangent.pairValue_next
