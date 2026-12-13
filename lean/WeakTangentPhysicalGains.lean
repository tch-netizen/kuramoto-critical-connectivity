import WeakTangentPhysicalCubic

open scoped BigOperators

namespace KuramotoCore.QuarterKernel.WeakTangent

theorem total_four (f : Fin 4 → ℝ) : (∑ i,f i) = f 0+f 1+f 2+f 3 := by
  simp only [Fin.sum_univ_succ]
  change f 0+(f 1+(f 2+(f 3+0)))=_
  ring

theorem total_shift_one (f : Fin 4 → ℝ) : (∑ i : Fin 4,f (i+1))=(∑ i,f i) := by
  rw [total_four,total_four]
  change f 1+f 2+f 3+f 0=_
  ring

theorem mean_gain (S : Fin 4 → ℝ) (hs : (∑i,S i)=0) :
    -(∑i,a i*S i^2)+2*(G*S 0+Gp*S 2)*(S 1+S 3) ≤ -2*(∑i,S i^2) := by
  have hmain : 397/100*(∑i,S i^2) ≤ ∑i,a i*S i^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (a_bound i).1 (sq_nonneg _)
  rw [total_four] at hs
  rw [total_four (fun i => S i^2)] at hmain ⊢
  have hc : S 1+S 3 = -(S 0+S 2) := by linarith only [hs]
  rw [hc]
  have hp : 0 ≤ G+Gp := by linarith only [G_box.1,Gp_box.1]
  have hd : |G-Gp| ≤ 131/100 := by
    rw [abs_le]; constructor <;> linarith only [G_box.1,G_box.2,Gp_box.1,Gp_box.2]
  obtain ⟨hl,hr⟩ := abs_le.mp hd
  linarith only [hmain,mul_nonneg hp (sq_nonneg (S 0+S 2)),
    mul_le_mul_of_nonneg_right hl (sq_nonneg (S 0)),
    mul_le_mul_of_nonneg_right hr (sq_nonneg (S 2)),
    sq_nonneg (S 0),sq_nonneg (S 1),sq_nonneg (S 2),sq_nonneg (S 3)]

theorem mixed_gain (S V : Fin 4 → ℝ) (hv : ∀i,0≤V i) :
    (∑i,(mix21 i*V i*S (i+1)+mix12 i*S i*V (i+1))) ≤
      1/2*(∑i,S i^2)+1800*(∑i,V i)^2 := by
  let R := Real.sqrt (∑i,S i^2)
  have hR : R^2=(∑i,S i^2) := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hs (i : Fin 4) : |S i| ≤ R := by
    have hi : S i^2 ≤ (∑i,S i^2) :=
      Finset.single_le_sum (f:=fun i => S i^2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith only [hR,hi,sq_abs (S i),show 0 ≤ R from Real.sqrt_nonneg _]
  have step (i : Fin 4) :
      mix21 i*V i*S (i+1)+mix12 i*S i*V (i+1) ≤ 30*R*V i + 30*R*V (i+1) := by
    apply add_le_add
    · apply (le_abs_self _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg (hv i)]
      have he := mul_le_mul (mul_le_mul (mix21_bound i) (hs (i+1))
        (abs_nonneg _) (by norm_num)) (le_refl (V i)) (hv i) (by
          exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      linarith only [he]
    · apply (le_abs_self _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg (hv (i+1))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (mix12_bound i) (hs i)
        (abs_nonneg _) (by norm_num)) (hv (i+1))
  apply (Finset.sum_le_sum fun i _ => step i).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,total_shift_one]
  linarith only [sq_nonneg (R-60*(∑i,V i)),hR]

theorem center_pure_gain (m V U : Fin 4 → ℝ) (b : ℝ)
    (hb : 0≤b) (hv : ∀i,0≤V i) (hu : ∀i,|U i|≤b*V i) :
    pureCube 0*U 0*(m 1-m 3) ≤ 220*shift m*b*(∑i,V i) := by
  have hd : |m 1-m 3| ≤ 2*shift m := by
    have he : m 1-m 3=delta m 1-delta m 3 := by
      unfold delta
      rw [show mStar 1=1 by simp [mStar],show mStar 3=1 by
        unfold mStar; rw [if_neg (by decide : (3:Fin 4)≠2)]]
      ring
    rw [he]
    linarith only [abs_sub (delta m 1) (delta m 3),delta_bound m 1,delta_bound m 3]
  have ht : 0 ≤ ∑i,V i := Finset.sum_nonneg fun i _ => hv i
  have hU := (hu 0).trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f:=V) (fun i _ => hv i) (Finset.mem_univ 0)) hb)
  have hw := mul_le_mul (mul_le_mul (pureCube_bound 0) hU (abs_nonneg _) (by norm_num))
    hd (abs_nonneg _) (by positivity)
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul]
  linarith only [hw,mul_nonneg (mul_nonneg (shift_nonneg m) hb) ht]

end KuramotoCore.QuarterKernel.WeakTangent

#print axioms KuramotoCore.QuarterKernel.WeakTangent.mean_gain
#print axioms KuramotoCore.QuarterKernel.WeakTangent.mixed_gain
#print axioms KuramotoCore.QuarterKernel.WeakTangent.center_pure_gain
