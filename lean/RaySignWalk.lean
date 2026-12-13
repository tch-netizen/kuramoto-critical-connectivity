import RaySignEval

namespace KuramotoCore.Round12.RaySign
open Finset

variable {a b : Mat} {x l : Bool} {u v y z : ℝ}

theorem seed_eval (hu : 0≤u) (hv : 0≤v) (hy : 0≤y) (hz : 0≤z)
    (h : Accepts (seed x false a 24) (seed x true b 24) (side x true u v y z)) :
    Accepts a b (side x true (20711*u) (50000*v+50000*u) y z) := by
  have hs (m : ℕ) (hm : m≤24)
      (ha : Accepts (seed x false a m) (seed x true b m)
        (stage x true 50000 50000 20711 m u v y z)) :
      Accepts a b (stage x true 50000 50000 20711 0 u v y z) := by
    induction m with
    | zero => exact ha
    | succ m ih =>
      apply ih (by omega)
      rw [seed,seed] at ha
      have ht := accepts_round (stage_pos hu hv hy hz _ _ _ _ _ _) _ ha
      unfold Accepts at ht
      rw [step_eval hm,step_eval hm] at ht
      exact ht
  have hh := hs 24 le_rfl (by rw [stage_last]; exact h)
  rw [stage_first] at hh
  push_cast at hh
  exact hh

theorem branch_eval (hu : 0≤u) (hv : 0≤v) (hy : 0≤y) (hz : 0≤z)
    (h : Accepts (branch x l false a) (branch x l true b) (side x l u v y z)) :
    Accepts a b (side x l u (2*v+u) y z) := by
  have hs (m : ℕ) (hm : m≤24)
      (ha : Accepts (divide x l a m) (divide x l b m)
        (stage x l 2 1 1 m u v y z)) :
      Accepts a b (stage x l 2 1 1 0 u v y z) := by
    induction m with
    | zero => exact ha
    | succ m ih =>
      apply ih (by omega)
      unfold Accepts at ha
      rw [divide,divide,step_eval hm,step_eval hm] at ha
      exact ha
  have hh := hs 24 le_rfl (accepts_round (stage_pos hu hv hy hz _ _ _ _ _ _) 24
    (by rw [stage_last]; exact h))
  rw [stage_first] at hh
  simpa only [Nat.cast_ofNat,Nat.cast_one,one_mul] using hh

def Good (a b : Mat) :=
  ∀ X T Y S : ℝ, 0≤X → 0≤T → 0≤Y → 0≤S → Accepts a b (hm X T Y S)

private theorem side_good (h : Good a b) (x l : Bool) (hu : 0≤u) (hv : 0≤v)
    (hy : 0≤y) (hz : 0≤z) : Accepts a b (side x l u v y z) := by
  cases l
  · rw [side_rev]
    cases x
    · rw [side_Y]; exact h _ _ _ _ hy hz hv hu
    · exact h _ _ _ _ hv hu hy hz
  · cases x
    · rw [side_Y]; exact h _ _ _ _ hy hz hu hv
    · exact h _ _ _ _ hu hv hy hz

theorem combine (hl : Good (branch x true false a) (branch x true true b))
    (hr : Good (branch x false false a) (branch x false true b)) : Good a b := by
  have h {u v y z : ℝ} (hu : 0≤u) (hv : 0≤v) (hy : 0≤y) (hz : 0≤z) :
      Accepts a b (side x true u v y z) := by
    rcases le_total u v with he|he
    · have ht : 0≤(v-u)/2 := by linarith only [he]
      have h := branch_eval hu ht hy hz (side_good hl x true hu ht hy hz)
      rwa [show 2*((v-u)/2)+u=v by ring] at h
    · have ht : 0≤(u-v)/2 := by linarith only [he]
      have h := branch_eval hv ht hy hz (side_good hr x false hv ht hy hz)
      rwa [show 2*((u-v)/2)+v=u by ring,side_rev] at h
  intro X T Y S hX hT hY hS
  cases x
  · rw [←side_Y]; exact h hY hS hX hT
  · exact h hX hT hY hS

theorem walk_good {c : Cert} (ha : ∀i,a i<B) (hb : ∀i,b i<B)
    (h : walk c (word a) (word b)) : Good a b := by
  induction c generalizing a b with
  | leaf =>
    simp only [walk,Bool.and_eq_true] at h
    have hh := signs ha hb h.1.1 h.1.2 h.2
    intro X T Y S hX hT hY hS
    apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh i)
      (show 0≤hm X T Y S i by unfold hm fac; positivity)
  | node x l r ih ig =>
    simp only [walk,Bool.and_eq_true] at h
    have ua := guard_mass ha h.1.1.1
    have ub := guard_mass hb h.1.1.2
    simp only [branch_word _ _ _ ua,branch_word _ _ _ ub] at h
    exact combine (ih (branch_bound _ _ _ ua) (branch_bound _ _ _ ub) h.1.2)
      (ig (branch_bound _ _ _ ua) (branch_bound _ _ _ ub) h.2)

theorem accepts_scaled {f : Idx→ℝ} (h : Accepts (scaled a) (scaled b) f) :
    Accepts a b f := by
  simp only [Accepts,dot,scaled,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    mul_assoc,←mul_sum] at h
  exact le_of_mul_le_mul_left h (by positivity)

theorem accepts_start {X Y : ℝ} (h : Good (prep false a) (prep true b))
    (hx : 0≤X) (hx' : X≤20711/50000) (hy : 0≤Y) (hy' : Y≤20711/50000) :
    Accepts a b (hm X 1 Y 1) := by
  have h₁ : 0≤X/20711 := by positivity
  have h₂ : 0≤1/50000-X/20711 := by linarith only [hx']
  have h₃ : 0≤Y/20711 := by positivity
  have h₄ : 0≤1/50000-Y/20711 := by linarith only [hy']
  unfold prep at h
  have ha := seed_eval h₃ h₄ h₁ h₂ (side_good h false true h₃ h₄ h₁ h₂)
  rw [show 20711*(Y/20711)=Y by ring,show 50000*(1/50000-Y/20711)+50000*(Y/20711)=1 by ring,
    side_Y,←side_X] at ha
  have hb := seed_eval h₁ h₂ hy zero_le_one ha
  rw [show 20711*(X/20711)=X by ring,show 50000*(1/50000-X/20711)+50000*(X/20711)=1 by ring,
    side_X] at hb
  exact accepts_scaled hb

#print axioms seed_eval
#print axioms branch_eval
#print axioms Good
#print axioms combine
#print axioms walk_good
#print axioms accepts_scaled
#print axioms accepts_start

end KuramotoCore.Round12.RaySign
