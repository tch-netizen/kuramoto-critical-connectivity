import WeakMassTrim
import ProjectiveRepresentative

open scoped BigOperators
namespace KuramotoCore.Round12.WeakStray
open TinyTrial QuarterKernel.OrderedMass

def orientationPeriod (k : Fin 4) (b : Bool) (l : Fin 4) : ℤ :=
  if b then (if k<l then 1 else 0) else (if k.val+l.val<4 then 0 else -1)

theorem orientation_angle (k : Fin 4) (b : Bool) (l : Fin 4) :
    QuarterSupport.angle (dihedralIndex k b l)=QuarterSupport.angle k+
      (if b then -QuarterSupport.angle l else QuarterSupport.angle l)+
      2*Real.pi*(orientationPeriod k b l : ℝ) := by
  have hh : ((dihedralIndex k b l).val : ℤ)=(k.val : ℤ)+
      (if b then -(l.val : ℤ) else (l.val : ℤ))+4*orientationPeriod k b l := by
    fin_cases k <;> cases b <;> fin_cases l <;> decide
  have hr : ((dihedralIndex k b l).val : ℝ)=(k.val : ℝ)+
      (if b then -(l.val : ℝ) else (l.val : ℝ))+4*(orientationPeriod k b l : ℝ) := by
    have he := congrArg (fun z : ℤ => (z : ℝ)) hh
    simpa only [Int.cast_natCast,Int.cast_add,Int.cast_mul,Int.cast_ofNat,
      Int.cast_neg,apply_ite] using he
  unfold QuarterSupport.angle
  rw [hr]
  split <;> ring

theorem orientation_far (x s : ℝ) (k : Fin 4)
    (hx : s≤Real.cos x^2 ∧ s≤Real.sin x^2) :
    s≤Real.cos (x-QuarterSupport.angle k)^2 ∧
    s≤Real.sin (x-QuarterSupport.angle k)^2 := by
  rw [Real.cos_sub,Real.sin_sub,(QuarterSupport.angle_trig k).1,(QuarterSupport.angle_trig k).2]
  fin_cases k <;> simp [QuarterSupport.quarterCos,QuarterSupport.quarterSin]
  all_goals first | exact hx | exact hx.symm

/-- Rotate the four labels and reflect the whole configuration if necessary.
Centering, variance and absolute offsets are preserved exactly. -/
theorem orient_weak_quarter_lifts {n : ℕ} (G : Graph n)
    {θ : Phase n} (h : IsLocalMinimum G θ) (hns : ¬Synchronous θ)
    (α : ℝ) (B : Finset (Fin n)) (j : Fin n→Fin 4) (m : Fin n→ℤ) (u : Phase n)
    (hθ : ∀ i,θ i=α+QuarterSupport.angle (j i)+u i+(2*Real.pi)*(m i : ℝ))
    (hz : (∑i∈B,u i)=0) (ε s : ℝ)
    (hfar : ∀ e∈outside B,s≤Real.cos (θ e-α)^2 ∧ s≤Real.sin (θ e-α)^2) :
    ∃ (ψ : Phase n) (β : ℝ) (j' : Fin n→Fin 4) (m' : Fin n→ℤ) (v : Phase n),
      (ψ=θ ∨ ψ=(fun i => -θ i)) ∧ IsLocalMinimum G ψ ∧ ¬Synchronous ψ ∧
      (∀ i,ψ i=β+QuarterSupport.angle (j' i)+v i+(2*Real.pi)*(m' i : ℝ)) ∧
      (∑i∈B,v i)=0 ∧ (∀ i,|v i|=|u i|) ∧
      (∑i∈B,|v i|)=(∑i∈B,|u i|) ∧ variance B v=variance B u ∧
      (∀ e∈outside B,s≤Real.cos (ψ e-β)^2 ∧ s≤Real.sin (ψ e-β)^2) ∧
      weakRetained G B j' ε=weakRetained G B j ε ∧
      (∀l,(group (weakRetained G B j' ε) j' l).card≤(group (weakRetained G B j' ε) j' 0).card) ∧
      (group (weakRetained G B j' ε) j' 3).card≤(group (weakRetained G B j' ε) j' 1).card := by
  obtain ⟨k,b,hmax,h13⟩ := exists_ordered_dihedral
    (fun l => ((group (weakRetained G B j ε) j l).card:ℝ))
  let e := Equiv.ofBijective (dihedralIndex k b) (dihedralIndex_bijective k b)
  let j' : Fin n→Fin 4 := fun i => e.symm (j i)
  have hj : ∀i,j i=dihedralIndex k b (j' i) := fun i => (e.apply_symm_apply _).symm
  have he := weakRetained_group_dihedral G B j j' ε k b hj
  have hmax' : ∀l,(group (weakRetained G B j' ε) j' l).card≤
      (group (weakRetained G B j' ε) j' 0).card := by
    intro l
    rw [he,he]
    exact_mod_cast hmax l
  have h13' : (group (weakRetained G B j' ε) j' 3).card≤
      (group (weakRetained G B j' ε) j' 1).card := by
    rw [he,he]
    exact_mod_cast h13
  have hlift (i : Fin n) : θ i=α+QuarterSupport.angle k+
      (if b then -QuarterSupport.angle (j' i) else QuarterSupport.angle (j' i))+u i+
      (2*Real.pi)*((m i+orientationPeriod k b (j' i) : ℤ) : ℝ) := by
    rw [hθ i,hj i,orientation_angle,Int.cast_add]
    ring
  have hfar' (i : Fin n) (hi : i∈outside B) :
      s≤Real.cos (θ i-(α+QuarterSupport.angle k))^2 ∧
      s≤Real.sin (θ i-(α+QuarterSupport.angle k))^2 := by
    rw [← sub_sub]
    exact orientation_far _ _ k (hfar i hi)
  have hR := weakRetained_dihedral G B j j' ε k b hj
  cases hb : b
  · refine ⟨θ,α+QuarterSupport.angle k,j',fun i => m i+orientationPeriod k b (j' i),u,
      Or.inl rfl,h,hns,?_,hz,fun _ => rfl,rfl,rfl,hfar',hR,hmax',h13'⟩
    intro i
    have hh : (if b then -QuarterSupport.angle (j' i) else QuarterSupport.angle (j' i))=
        QuarterSupport.angle (j' i) := if_neg (by rw [hb];decide)
    exact (hlift i).trans (by rw [hh])
  · refine ⟨fun i => -θ i,-(α+QuarterSupport.angle k),j',
      fun i => -(m i+orientationPeriod k b (j' i)),fun i => -u i,
      Or.inr rfl,Projective.localMinimum_phase_neg G h,Projective.nonsynchronous_phase_neg hns,
      ?_,?_,fun _ => abs_neg _,?_,?_,?_,hR,hmax',h13'⟩
    · intro i
      have hh : (if b then -QuarterSupport.angle (j' i) else QuarterSupport.angle (j' i))=
          -QuarterSupport.angle (j' i) := if_pos hb
      dsimp only
      rw [hlift i,hh,Int.cast_neg]
      ring
    · rw [Finset.sum_neg_distrib,hz,neg_zero]
    · simp only [abs_neg]
    · simp only [variance,neg_sq]
    · intro i hi
      have heq : -θ i- -(α+QuarterSupport.angle k)= -(θ i-(α+QuarterSupport.angle k)) := by ring
      rw [heq,Real.cos_neg,Real.sin_neg,neg_sq]
      exact hfar' i hi

end KuramotoCore.Round12.WeakStray
#print axioms KuramotoCore.Round12.WeakStray.orientation_angle
#print axioms KuramotoCore.Round12.WeakStray.orientation_far
#print axioms KuramotoCore.Round12.WeakStray.orient_weak_quarter_lifts
