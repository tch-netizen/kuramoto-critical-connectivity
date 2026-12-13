import ArcCaps
import Mathlib.Data.List.Perm.Subperm

/-!
A radix certificate for bivariate signs.  Monomials are counted with multiplicity.
Substitution at a single pair of large natural numbers permits kernel checking
by integer arithmetic. The count and exponent bounds prevent carries and collisions.
-/

namespace KuramotoCore.Round12.Arc.Digits

def verify (B : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, v => v == 0
  | n + 1, u, v => decide (v % B ≤ u % B) && verify B n (u / B) (v / B)

theorem verify_digits {B n u v : ℕ} (h : verify B n u v) (k : ℕ) :
    (v / B^k) % B ≤ (u / B^k) % B := by
  induction n generalizing u v k with
  | zero =>
    simp only [verify, beq_iff_eq] at h
    simp [h]
  | succ n ih =>
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
    cases k with
    | zero => simpa using h.1
    | succ k =>
      simpa only [Nat.div_div_eq_div_mul, pow_succ'] using ih h.2 k

def encode (B : ℕ) (l : List ℕ) := (l.map fun i => B^i).sum

theorem split_digits (B k : ℕ) (hB : 0 < B) (l : List ℕ) :
    ∃ a r : ℕ, encode B l = r+B^k*(l.count k + B*a) ∧ r*B ≤ l.length*B^k := by
  induction l with
  | nil => exact ⟨0,0,by simp [encode], by simp⟩
  | cons j l ih =>
    obtain ⟨a,r,he,hr⟩ := ih
    rw [show encode B (j::l) = B^j + encode B l by simp [encode], he, List.length_cons]
    rcases lt_trichotomy j k with h|h|h
    · refine ⟨a,B^j+r,?_,?_⟩
      · simp only [List.count_cons_of_ne h.ne]
        ring
      · have hp := Nat.pow_le_pow_right hB h
        rw [Nat.pow_succ] at hp
        rw [add_mul, add_mul, one_mul]
        omega
    · subst j
      refine ⟨a,r,?_,hr.trans (Nat.mul_le_mul_right _ (by omega))⟩
      rw [List.count_cons_self]
      ring
    · refine ⟨a+B^(j-(k+1)),r,?_,hr.trans (Nat.mul_le_mul_right _ (by omega))⟩
      rw [List.count_cons_of_ne h.ne']
      have hp : B^j = B^k*B*B^(j-(k+1)) := by
        rw [← pow_succ, ← pow_add, Nat.add_sub_of_le h]
      rw [hp]
      ring

theorem digit_eq {B : ℕ} (k : ℕ) (l : List ℕ) (hl : l.length < B) :
    (encode B l / B^k) % B = l.count k := by
  have hB : 0 < B := by omega
  obtain ⟨a,r,he,hr⟩ := split_digits B k hB l
  have hp : 0 < B^k := by positivity
  have hlt : r < B^k := by
    apply Nat.lt_of_mul_lt_mul_right (a := B)
    rw [mul_comm (B^k)]
    exact lt_of_le_of_lt hr (Nat.mul_lt_mul_of_pos_right hl hp)
  have hc : l.count k < B := lt_of_le_of_lt List.count_le_length hl
  rw [he, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlt, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

theorem eval_mono {B n : ℕ} (u v : List ℕ) (hu : u.length < B) (hv : v.length < B)
    (h : verify B n (encode B u) (encode B v))
    (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (v.map f).sum ≤ (u.map f).sum := by
  have hsub : List.Subperm v u := by
    apply List.subperm_iff_count.mpr
    intro i
    simpa only [digit_eq i v hv, digit_eq i u hu] using verify_digits h i
  obtain ⟨m,hperm,hsub'⟩ := hsub
  obtain ⟨l,he⟩ := hsub'.exists_perm_append
  rw [← (hperm.map f).sum_eq]
  rw [(he.map f).sum_eq, List.map_append, List.sum_append]
  exact le_add_of_nonneg_right (List.sum_nonneg (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact hf i))

abbrev Monos := List (ℕ × ℕ)

def ev {R : Type} [CommSemiring R] (l : Monos) (x y : R) :=
  (l.map fun i => x^i.1*y^i.2).sum

def pack (d : ℕ) (l : Monos) := l.map fun i => i.1+d*i.2

theorem ev_len (l : Monos) : ev l (1 : ℕ) 1 = l.length := by
  induction l <;> simp_all [ev,add_comm]

theorem ev_pack (B d : ℕ) (l : Monos) : ev l B (B^d) = encode B (pack d l) := by
  simp [ev, encode, pack, Function.comp_def, pow_add, pow_mul]

theorem ev_pack_real (B d : ℕ) (l : Monos) (hB : 0 < B)
    (hl : ev l B 1 < B^d) (x y : ℝ) :
    ev l x y = ((pack d l).map fun i => x^(i%d)*y^(i/d)).sum := by
  unfold ev pack
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨a,b⟩ ha
  have hm : B^a * (1:ℕ)^b ∈ l.map (fun i => B^i.1 * (1:ℕ)^i.2) :=
    List.mem_map_of_mem ha
  have hh : B^a ≤ ev l B 1 := by
    simpa [ev] using List.single_le_sum (fun z _ => Nat.zero_le z) _ hm
  have hd : a < d := by
    by_contra! h
    exact (not_le_of_gt hl) ((Nat.pow_le_pow_right hB h).trans hh)
  simp [Nat.mod_eq_of_lt hd, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by omega : 0 < d),
    Nat.div_eq_of_lt hd]

end KuramotoCore.Round12.Arc.Digits

