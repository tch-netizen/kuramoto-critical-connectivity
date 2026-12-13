import GaugeFastWide

namespace KuramotoCore.Round12.Quartic.Gauge.Fast.Wide

abbrev Functional := (ℕ → ℝ) → ℝ

/-- A finite coefficient sequence with absolute mass at most m.
The third index is evaluation against arbitrary real test data. -/
inductive Rep : ℤ → ℤ → Functional → Prop where
  | zero {m : ℤ} (hm : 0 ≤ m) : Rep m 0 (fun _ => 0)
  | cons {m h a z : ℤ} {f : Functional} (ha : |a|+h ≤ m) (hf : Rep h z f) :
      Rep m (a+radix*z) (fun v => (a:ℝ)*v 0+f (fun i => v (i+1)))

namespace Rep

variable {m h z w : ℤ} {f g : Functional}

theorem nonneg (hf : Rep m z f) : 0 ≤ m := by
  induction hf with
  | zero hm => exact hm
  | cons ha _ ih => exact (add_nonneg (abs_nonneg _) ih).trans ha

theorem weaken (hf : Rep m z f) (hm : m ≤ h) : Rep h z f := by
  cases hf with
  | zero he => exact .zero (he.trans hm)
  | cons ha hp => exact .cons (ha.trans hm) hp

theorem shift (hf : Rep m z f) :
    Rep m (radix*z) (fun v => f (fun i => v (i+1))) := by
  simpa only [zero_add,Int.cast_zero,zero_mul] using
    cons (a:=0) (show |(0:ℤ)|+m ≤ m by simp) hf

theorem mono (a : ℤ) (n : ℕ) :
    Rep |a| (a*radix^n) (fun v => (a:ℝ)*v n) := by
  induction n with
  | zero =>
    simpa only [mul_zero,add_zero,pow_zero,mul_one] using
      cons (a:=a) (show |a|+0 ≤ |a| by simp) (zero (le_refl 0))
  | succ n ih =>
    rw [pow_succ,← mul_assoc,mul_comm]
    exact ih.shift

theorem add (hf : Rep m z f) (hg : Rep h w g) :
    Rep (m+h) (z+w) (fun v => f v+g v) := by
  induction hf generalizing h w g with
  | zero he =>
    simpa only [zero_add] using hg.weaken (show h ≤ _+h from le_add_of_nonneg_left he)
  | @cons m m' a y p ha hp ih =>
    cases hg with
    | zero he =>
      simpa only [add_zero] using (cons ha hp).weaken (le_add_of_nonneg_right he)
    | @cons _ h' b t q hb hq =>
      have hab : |a+b|+(m'+h') ≤ m+h := by linarith only [ha,hb,abs_add_le a b]
      have ht := cons hab (ih hq)
      convert ht using 1
      · ring
      · funext v
        push_cast
        ring

theorem smul (hf : Rep m z f) (a : ℤ) :
    Rep (|a| * m) (a*z) (fun v => (a:ℝ)*f v) := by
  induction hf with
  | zero he =>
    simpa only [mul_zero] using zero (mul_nonneg (abs_nonneg a) he)
  | @cons m m' b y p hb hp ih =>
    have hab : |a*b|+|a| * m' ≤ |a| * m := by
      rw [abs_mul,← mul_add]
      exact mul_le_mul_of_nonneg_left hb (abs_nonneg a)
    have ht := cons hab ih
    convert ht using 1
    · ring
    · funext v
      push_cast
      ring

theorem mul (hf : Rep m z f) (hg : Rep h w g) :
    Rep (m*h) (z*w) (fun v => f (fun i => g (fun j => v (i+j)))) := by
  induction hf with
  | zero he =>
    simpa only [zero_mul] using zero (mul_nonneg he hg.nonneg)
  | @cons m m' a y p ha hp ih =>
    have ht := ((hg.smul a).add ih.shift).weaken
      (show |a| * h+m'*h ≤ m*h by rw [← add_mul]; exact mul_le_mul_of_nonneg_right ha hg.nonneg)
    convert ht using 1
    · ring
    · funext v
      simp only [zero_add,Nat.succ_add]

end Rep
end KuramotoCore.Round12.Quartic.Gauge.Fast.Wide

#print axioms KuramotoCore.Round12.Quartic.Gauge.Fast.Wide.Rep.mul
