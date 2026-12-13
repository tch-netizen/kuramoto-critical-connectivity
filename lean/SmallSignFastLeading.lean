import SmallSignFastGrid

namespace KuramotoCore.Round12.SmallSign
namespace Fast
open Finset Filter Topology
noncomputable section

variable {χ : Mode} {l : Terms Coeff} {k : ℕ} {s r : ℝ}

theorem extracted {a C : ℝ} (w : Witness l) (hs : 0≤s) (hs' : s≤1)
    (hj : ∀ t : ℝ, 0≤t → t≤1 → |radial χ l t s-t^k*a|≤C*t^(k+1)) (r : ℝ) :
    value (coeffs χ w) r s=r^k*(total (χ.X 0 s)*total (χ.Y 0 s)*a)+
      r^(k+1)*tailAt (coeffs χ w) s (k+1) r := by
  let g := fun t=>total (χ.X t s)*total (χ.Y t s)
  have hg : Continuous g := by
    apply Continuous.mul <;> apply total_cont.comp <;> cases χ <;> simp only [Mode.X,Mode.Y] <;> fun_prop
  have ht := (tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi 0) (hg.tendsto 0)).mul (extract_limit hj)
  have hv : Tendsto (fun t=>tailAt (coeffs χ w) s 0 t/t^k) (𝓝[>] 0) (𝓝 (g 0*a)) := by
    apply ht.congr'
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with t ht'
    rw [tailAt_zero,coeffs_eval χ w ht'.1.le ht'.2 hs hs',←mul_div_assoc]
  simpa only [g,tailAt_zero,Nat.zero_add] using tailAt_recover _ _ _ _ _ hv r

theorem ordinary_trim (w : Witness l) (hj : k≠0 → Vanishes χ l k)
    (hs : 0≤s) (hs' : s≤1) (r : ℝ) :
    value (coeffs χ w) r s=value (trimmed k (coeffs χ w)) r s := by
  rw [trimmed_eval]
  cases k with
  | zero => simp [tailAt_zero]
  | succ k =>
    obtain ⟨C,_,hc⟩ := hj (Nat.succ_ne_zero _) s hs hs'
    have hh : ∀t : ℝ, 0≤t → t≤1 → |radial χ l t s-t^k*0|≤C*t^(k+1) := by
      simpa using hc
    simpa only [mul_zero,zero_add] using extracted w hs hs' hh r

theorem critical_trim {q m : Coeff} (w : Witness l) (hj : Critical l q m)
    (hs : 0≤s) (hs' : s≤1) (r : ℝ) :
    value (coeffs .forward w) r s=r^2*(q.val*(s-m.val)^2)+
      value (trimmed 3 (coeffs .forward w)) r s := by
  obtain ⟨C,_,hc⟩ := hj s hs hs'
  rw [trimmed_eval]
  simpa only [Mode.X,Mode.Y,zero_mul,total_zero,mul_one,one_mul] using
    extracted w hs hs' hc r

theorem diff_le (χ : Mode) (w : Witness l) (k : ℕ) (hr : 0≤r) (hs : 0≤s) :
    diff (trimmed k (grid χ false w)) (trimmed k (grid χ true w)) r s≤
      (unit:ℝ)^2*value (trimmed k (coeffs χ w)) r s := by
  simp only [diff,hm,fac,one_pow,mul_one,dot,value,←sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  by_cases h : k ≤ i.1.val
  · simp only [trimmed,h,if_true,←sub_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (coeffs_le χ w i) (by positivity)) (by positivity)
  · simp [trimmed,h]

theorem radial_of_ge (w : Witness l) (hr : 0≤r) (hr' : r≤1) (hs : 0≤s) (hs' : s≤1)
    (hv : 0≤(unit:ℝ)^2*value (coeffs χ w) r s) : 0≤radial χ l r s := by
  obtain ⟨hx,hx',hy,hy'⟩ := χ.bounds hr hr' hs hs'
  rw [coeffs_eval χ w hr hr' hs hs'] at hv
  have hsc : 0<(unit:ℝ) := by exact unit_pos_real
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hv (pow_pos hsc _))
    (mul_pos (total_pos hx hx') (total_pos hy hy'))

end

#print axioms extracted
#print axioms ordinary_trim
#print axioms critical_trim
#print axioms diff_le
#print axioms radial_of_ge

end Fast
end KuramotoCore.Round12.SmallSign
