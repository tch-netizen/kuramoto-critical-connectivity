import SmallSignEval

namespace KuramotoCore.Round12.SmallSign
open Finset
set_option exponentiation.threshold 512

variable {a b : Mat} {x l : Bool} {u v y z : ℝ}

theorem seed_eval
    (h : Accepts (seed x a (deg x)) (seed x b (deg x)) (side x true u v y z)) :
    Accepts a b (side x true u (v+u) y z) := by
  have hs (m : ℕ) (hm : m≤deg x)
      (ha : Accepts (seed x a m) (seed x b m) (stage x true 1 1 1 m u v y z)) :
      Accepts a b (stage x true 1 1 1 0 u v y z) := by
    induction m with
    | zero => exact ha
    | succ m ih =>
      apply ih (by omega)
      unfold Accepts at ha
      rw [seed,seed,step_eval hm,step_eval hm] at ha
      exact ha
  have hh := hs (deg x) le_rfl (by rw [stage_last]; exact h)
  rw [stage_first] at hh
  simpa only [Nat.cast_one,one_mul] using hh

theorem branch_eval (hu : 0≤u) (hv : 0≤v) (hy : 0≤y) (hz : 0≤z)
    (h : Accepts (branch x l false a) (branch x l true b) (side x l u v y z)) :
    Accepts a b (side x l u (2*v+u) y z) := by
  have hs (m : ℕ) (hm : m≤(deg x))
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
  have hh := hs (deg x) le_rfl (accepts_round (stage_pos hu hv hy hz _ _ _ _ _ _) (deg x)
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


def GoodTwo (a b c d : Mat) :=
  ∀ X T Y S : ℝ, 0≤X → 0≤T → 0≤Y → 0≤S →
    Accepts a b (hm X T Y S) ∨ Accepts c d (hm X T Y S)

variable {c d : Mat}

private theorem side_two (h : GoodTwo a b c d) (x l : Bool) (hu : 0≤u) (hv : 0≤v)
    (hy : 0≤y) (hz : 0≤z) :
    Accepts a b (side x l u v y z) ∨ Accepts c d (side x l u v y z) := by
  cases l
  · rw [side_rev]
    cases x
    · rw [side_Y]; exact h _ _ _ _ hy hz hv hu
    · exact h _ _ _ _ hv hu hy hz
  · cases x
    · rw [side_Y]; exact h _ _ _ _ hy hz hu hv
    · exact h _ _ _ _ hu hv hy hz

theorem combine_two (hl : GoodTwo (branch x true false a) (branch x true true b)
      (branch x true false c) (branch x true true d))
    (hr : GoodTwo (branch x false false a) (branch x false true b)
      (branch x false false c) (branch x false true d)) : GoodTwo a b c d := by
  have h {u v y z : ℝ} (hu : 0≤u) (hv : 0≤v) (hy : 0≤y) (hz : 0≤z) :
      Accepts a b (side x true u v y z) ∨ Accepts c d (side x true u v y z) := by
    rcases le_total u v with he|he
    · have ht : 0≤(v-u)/2 := by linarith only [he]
      have h := (side_two hl x true hu ht hy hz).imp
        (branch_eval hu ht hy hz) (branch_eval hu ht hy hz)
      rwa [show 2*((v-u)/2)+u=v by ring] at h
    · have ht : 0≤(u-v)/2 := by linarith only [he]
      have h := (side_two hr x false hv ht hy hz).imp
        (branch_eval hv ht hy hz) (branch_eval hv ht hy hz)
      rwa [show 2*((u-v)/2)+v=u by ring,side_rev] at h
  intro X T Y S hX hT hY hS
  cases x
  · rw [←side_Y]; exact h hY hS hX hT
  · exact h hX hT hY hS

theorem walk_two_good {t : Cert} (ha : ∀i,a i<B) (hb : ∀i,b i<B)
    (hc : ∀i,c i<B) (hd : ∀i,d i<B)
    (h : walkTwo t (word a) (word b) (word c) (word d)) : GoodTwo a b c d := by
  induction t generalizing a b c d with
  | leaf =>
    simp only [walkTwo,Bool.and_eq_true,Bool.or_eq_true] at h
    intro X T Y S hX hT hY hS
    rcases h.2 with h₁|h₂
    · left
      apply walk_good (c:=.leaf) ha hb _ _ _ _ _ hX hT hY hS
      simp only [walk,Bool.and_eq_true]
      exact ⟨h.1.1.1,h₁⟩
    · right
      apply walk_good (c:=.leaf) hc hd _ _ _ _ _ hX hT hY hS
      simp only [walk,Bool.and_eq_true]
      exact ⟨⟨h.1.1.2,h.1.2⟩,h₂⟩
  | node x l r ih ig =>
    simp only [walkTwo,Bool.and_eq_true] at h
    have ua := guard_mass ha h.1.1.1.1.1
    have ub := guard_mass hb h.1.1.1.1.2
    have uc := guard_mass hc h.1.1.1.2
    have ud := guard_mass hd h.1.1.2
    simp only [branch_word _ _ _ ua,branch_word _ _ _ ub,
      branch_word _ _ _ uc,branch_word _ _ _ ud] at h
    exact combine_two
      (ih (branch_bound _ _ _ ua) (branch_bound _ _ _ ub) (branch_bound _ _ _ uc)
        (branch_bound _ _ _ ud) h.1.2)
      (ig (branch_bound _ _ _ ua) (branch_bound _ _ _ ub) (branch_bound _ _ _ uc)
        (branch_bound _ _ _ ud) h.2)

theorem accept_prep {X Y : ℝ}
    (h : Accepts (prep a) (prep b) (hm X (1-X) Y (1-Y))) :
    Accepts a b (hm X 1 Y 1) := by
  unfold prep at h
  rw [←side_Y] at h
  have ht := seed_eval (x:=false) h
  rw [show 1-Y+Y=1 by ring,side_Y,←side_X] at ht
  have hr := seed_eval (x:=true) ht
  rwa [show 1-X+X=1 by ring,side_X] at hr

#print axioms seed_eval
#print axioms branch_eval
#print axioms Good
#print axioms combine
#print axioms walk_good
#print axioms GoodTwo
#print axioms combine_two
#print axioms walk_two_good
#print axioms accept_prep

end KuramotoCore.Round12.SmallSign
