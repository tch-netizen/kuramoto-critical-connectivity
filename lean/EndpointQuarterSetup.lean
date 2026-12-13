import ShiftedMaskApplication
import WeightedOrientationSetup
import WeakShiftTransfer

open scoped BigOperators
namespace KuramotoCore.QuarterRepair
open Round12.TinyTrial QuarterKernel Round12.PhysicalDual Round12.WeakStray


theorem rotate_small_three {n : ℕ} {ψ : Phase n} (α : ℝ) (j : Fin n→Fin 4) (m : Fin n→ℤ)
    (u : Phase n)
    (hθ : ∀ i,ψ i=α+QuarterSupport.angle (j i)+u i+(2*Real.pi)*(m i : ℝ)) :
    ∀ i,ψ i=(α+Real.pi/2)+QuarterSupport.angle (j i+3)+u i+
      (2*Real.pi)*((m i-(if j i=0 then 1 else 0):ℤ):ℝ) := by
  intro i
  rw [hθ i]
  generalize j i=q
  have hv : (q+3).val+1=q.val+4*(if q=0 then 1 else 0) := by fin_cases q <;> decide
  have hv' : ((q+3).val:ℝ)+1=(q.val:ℝ)+4*((if q=0 then 1 else 0:ℤ):ℝ) := by
    by_cases hq : q=0
    · rw [if_pos hq] at hv ⊢
      exact_mod_cast hv
    · rw [if_neg hq] at hv ⊢
      exact_mod_cast hv
  unfold QuarterSupport.angle
  rw [Int.cast_sub]
  linear_combination -Real.pi/2 * hv'

theorem rotate_small_group {n : ℕ} (B : Finset (Fin n)) (j : Fin n→Fin 4) (l : Fin 4) :
    group B (fun i=>j i+3) l=group B j (l+1) := by
  ext a
  simp only [group,Finset.mem_filter]
  have he : j a+3=l ↔ j a=l+1 := by
    generalize j a=q
    fin_cases q <;> fin_cases l <;> decide
  exact and_congr_right' he

/-- A positive absolute fourth-deficit radius at the endpoint forces the S7
mass pattern, without a hypothesis on any individual phase. -/
theorem endpoint_quarter_setup {n : ℕ} (hn : 0<n) (G : Graph n)
    [DecidableRel G.Adj] {θ : Phase n} (h : IsLocalMinimum G θ) (hns : ¬Synchronous θ)
    (hdegree : ∀ a,S7Explicit.mu0*(n : ℝ)≤(G.degree a : ℝ)+1)
    (hdef : (n : ℝ)-Real.sqrt (orderNormSq (fun i=>4*θ i))≤weakDeficit weakShiftRadius*(n : ℝ)) :
    ∃ (ψ : Phase n) (α : ℝ) (B : Finset (Fin n)) (j : Fin n→Fin 4) (m : Fin n→ℤ) (u : Phase n),
      IsLocalMinimum G ψ ∧ ¬Synchronous ψ ∧ 0<B.card ∧
      (∀ i,ψ i=α+QuarterSupport.angle (j i)+u i+(2*Real.pi)*(m i : ℝ)) ∧
      (∑ i∈B,u i)=0 ∧
      (∀ i∈B,|u i|≤weakShiftRadius/4) ∧
      ((outside B).card : ℝ)≤weakShiftRadius^2*(n : ℝ)/100 ∧
      ((∑ i∈B,|u i|)+((outside B).card : ℝ))/(n : ℝ)≤(1/800000)*(weakFar weakShiftRadius)^3/10000000 ∧
      (∀ e∈outside B,weakFar weakShiftRadius≤Real.cos (ψ e-α)^2 ∧ weakFar weakShiftRadius≤Real.sin (ψ e-α)^2) ∧
      (∀i, |((group B j i).card:ℝ)/((B.card:ℝ)/(3+criticalD))-
        (if i=2 then criticalD else 1)|≤1/10^30) := by
  obtain ⟨hs,ht,hq,hl⟩ := weakShiftRadius_bounds
  obtain ⟨ψ,α,B,j,m,u,hψ,hns',hB,hθ,hz,hu,hβ,htorque,hfar,hmax,h13⟩ :=
    exists_ordered_weak_quarter_setup hn G h hns weakShiftRadius weakShiftRadius_pos hs hdef
  obtain ⟨hbad,s,hshape⟩ := shifted_ordered_shape hn G hψ hns' B α j m u hθ weakShiftRadius
    weakShiftRadius_pos hs hu hβ hdegree htorque hfar hmax h13 hz weakShiftTolerance ht hq hl
  have hp := weakShift_transfer hn B (weakRetained G B j weakShiftRadius) j
    (weakRetained_subset G B j weakShiftRadius) hbad s hshape
  by_cases he : s=2
  · refine ⟨ψ,α,B,j,m,u,hψ,hns',hB,hθ,hz,hu,hβ,htorque,hfar,?_⟩
    simpa only [weakShiftSmall,if_pos he] using hp
  · refine ⟨ψ,α+Real.pi/2,B,(fun i=>j i+3),(fun i=>m i-(if j i=0 then 1 else 0)),
      u,hψ,hns',hB,rotate_small_three α j m u hθ,hz,hu,hβ,htorque,?_,?_⟩
    · intro i hi
      rw [← sub_sub,Real.cos_sub_pi_div_two,Real.sin_sub_pi_div_two,neg_sq]
      exact (hfar i hi).symm
    · intro i
      have hi : i+1=3 ↔ i=2 := by fin_cases i <;> decide
      rw [rotate_small_group]
      simpa only [weakShiftSmall,if_neg he,hi] using hp (i+1)

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.endpoint_quarter_setup
