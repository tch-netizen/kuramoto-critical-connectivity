import SmallSignTransform

namespace KuramotoCore.Round12.SmallSign
open Finset Filter Topology
noncomputable section

/-- A polynomial tail with the first k powers removed. -/
def tailAt (a : Idx → ℝ) (s : ℝ) (k : ℕ) (r : ℝ) :=
  ∑z,if k ≤ z.1.val then a z*(r^(z.1.val-k)*s^z.2.val) else 0

theorem tailAt_zero (a : Idx → ℝ) (r s : ℝ) : tailAt a s 0 r=value a r s := by
  simp [tailAt,value]

theorem tailAt_cont (a : Idx → ℝ) (s : ℝ) (k : ℕ) : Continuous (tailAt a s k) := by
  unfold tailAt
  apply continuous_finset_sum
  intro i _
  by_cases h : k ≤ i.1.val <;> simp only [h,if_true,if_false] <;> fun_prop

theorem tailAt_next (a : Idx → ℝ) (s : ℝ) (k : ℕ) (r : ℝ) :
    tailAt a s k r=tailAt a s k 0+r*tailAt a s (k+1) r := by
  simp only [tailAt,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases lt_trichotomy i.1.val k with h|h|h
  · simp [show ¬k ≤ i.1.val by omega,show ¬k+1 ≤ i.1.val by omega]
  · simp [h]
  · rw [if_pos h.le,if_pos h.le,if_pos (show k+1 ≤ i.1.val from h),zero_pow (by omega : i.1.val-k≠0)]
    rw [show i.1.val-k=i.1.val-(k+1)+1 by omega,pow_succ]; ring

theorem tailAt_recover (a : Idx → ℝ) (s : ℝ) (k m : ℕ) (L : ℝ)
    (h : Tendsto (fun r=>tailAt a s k r/r^m) (𝓝[>] 0) (𝓝 L)) (r : ℝ) :
    tailAt a s k r=r^m*L+r^(m+1)*tailAt a s (k+m+1) r := by
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0<x := self_mem_nhdsWithin
  induction m generalizing k with
  | zero =>
    simp only [pow_zero,div_one] at h
    have hv := tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi 0)
      ((tailAt_cont a s k).tendsto 0)
    have ht := tendsto_nhds_unique hv h
    simpa [ht] using tailAt_next a s k r
  | succ m ih =>
    have hv := tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi 0)
      ((tailAt_cont a s k).tendsto 0)
    have hr : Tendsto (fun x : ℝ=>x^(m+1)) (𝓝[>] 0) (𝓝 0) := by
      have hh := tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi 0)
        (((continuous_id : Continuous (fun x : ℝ=>x)).pow (m+1)).tendsto 0)
      simpa using hh
    have hv' : Tendsto (tailAt a s k) (𝓝[>] 0) (𝓝 0) := by
      have h' := h.mul hr
      rw [mul_zero] at h'
      apply h'.congr'
      filter_upwards [hpos] with t ht
      exact div_mul_cancel₀ _ (pow_ne_zero _ ht.ne')
    have ht := tendsto_nhds_unique hv hv'
    have hs : Tendsto (fun x=>tailAt a s (k+1) x/x^m) (𝓝[>] 0) (𝓝 L) := by
      apply h.congr'
      filter_upwards [hpos] with t ht'
      rw [tailAt_next a s k,ht,zero_add,pow_succ',mul_div_mul_left _ _ ht'.ne']
    rw [tailAt_next a s k,ht,zero_add,ih (k+1) hs,
      show k+1+m=k+(m+1) by omega,pow_succ,pow_succ]
    ring

theorem extract_limit {f : ℝ → ℝ} {a C : ℝ} {m : ℕ}
    (h : ∀r : ℝ,0 ≤ r → r ≤ 1 → |f r-r^m*a| ≤ C*r^(m+1)) :
    Tendsto (fun r=>f r/r^m) (𝓝[>] 0) (𝓝 a) := by
  have hr : Tendsto (fun r : ℝ=>r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh : Tendsto (fun r : ℝ=>C*r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=C)).mul hr
  have hh' : ∀ᶠ r : ℝ in 𝓝[>] 0, a-C*r ≤ f r/r^m ∧ f r/r^m ≤ a+C*r := by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with r hr'
    have hi := abs_le.mp (h r hr'.1.le hr'.2)
    rw [le_div_iff₀ (pow_pos hr'.1 _),div_le_iff₀ (pow_pos hr'.1 _)]
    rw [pow_succ] at hi
    constructor <;> linarith only [hi.1,hi.2]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using (tendsto_const_nhds (x:=a)).sub hh)
    (by simpa only [add_zero] using (tendsto_const_nhds (x:=a)).add hh)
    (hh'.mono fun _ h=>h.1) (hh'.mono fun _ h=>h.2)

end

#print axioms tailAt
#print axioms tailAt_zero
#print axioms tailAt_cont
#print axioms tailAt_next
#print axioms tailAt_recover
#print axioms extract_limit

end KuramotoCore.Round12.SmallSign
