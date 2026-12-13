import SmallSignStep

namespace KuramotoCore.Round12.SmallSign
open Finset
set_option exponentiation.threshold 512

/-- Coefficient arrays for the proof of correctness. -/
def rounded (d : ℕ) (neg : Bool) (a : Mat) : Mat := fun i=>rd d neg (a i)

def seed (x : Bool) (a : Mat) : ℕ → Mat
  | 0 => a
  | m+1 => step x true m 1 1 1 (seed x a m)
def prep (a : Mat) : Mat := seed false (seed true a 40) 20

def divide (x l : Bool) (a : Mat) : ℕ → Mat
  | 0 => a
  | m+1 => step x l m 2 1 1 (divide x l a m)

def branch (x l neg : Bool) (a : Mat) : Mat :=
  rounded (deg x) neg (divide x l a (deg x))

theorem rd_bound (d : ℕ) (neg : Bool) (u : ℕ) :
    2^d*rd d neg u≤u+2^d := by
  have hc : carry d neg≤2^d := by
    unfold carry
    split
    · rw [low_eq]; exact Nat.sub_le _ _
    · exact Nat.zero_le _
  rw [rd,mul_comm]
  exact le_trans (Nat.div_mul_le_self _ _) (Nat.add_le_add_left hc u)

theorem round_mass (d : ℕ) (neg : Bool) (a : Mat) :
    2^d*mass (rounded d neg a)≤mass a+2^d*861 := by
  have hh := sum_le_sum (s:=univ) (fun i _=>rd_bound d neg (a i))
  simp only [←mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
    smul_eq_mul] at hh
  rw [mul_comm _ 861]
  exact hh

theorem deg_max (x : Bool) : deg x≤40 := by cases x <;> decide

theorem seed_bound (x : Bool) (a : Mat) (m : ℕ) :
    mass (seed x a m)≤2^m*mass a := by
  induction m with
  | zero => simp [seed]
  | succ m ih =>
    rw [seed,pow_succ',mul_assoc]
    exact (step_mass _ x true m 1 1 1 (by decide)).trans (Nat.mul_le_mul_left 2 ih)

theorem seed_word (x : Bool) {a : Mat} (ha : mass a≤2^299)
    {m : ℕ} (hm : m≤deg x) : init x (word a) m=word (seed x a m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let b := seed x a m
    have hu : mass b≤2^339 := by
      have g := Nat.mul_le_mul (Nat.pow_le_pow_right (show 0<2 by decide)
        (show m≤40 by have := deg_max x; omega)) ha
      exact (seed_bound _ _ _).trans g
    have hb : ∀i,b i<B := fun i=>lt_of_le_of_lt ((mass_le b i).trans hu) (by decide +kernel)
    rw [init,ih (by omega),seed,word_step,word_move _ _ _ (show m<deg x by omega)]
    have he := word_select hb x true (m:=m) (by omega)
    have hs := word_split b x true m
    unfold b at *
    simp only [one_mul,if_true] at he ⊢
    rw [←he]
    omega

theorem prep_bound {a : Mat} (ha : mass a≤2^255) :
    mass (prep a)≤2^315 :=
  (seed_bound _ _ _).trans (Nat.mul_le_mul_left _ ((seed_bound _ _ _).trans (Nat.mul_le_mul_left _ ha)))

theorem prep_word {a : Mat} (ha : mass a≤2^255) :
    start (word a)=word (prep a) := by
  have g := seed_bound true a 40
  rw [start,seed_word _ (by omega) (show 40≤deg true by decide),
    seed_word _ (by omega) (show 20≤deg false by decide)]
  rfl

theorem divide_bound (x l : Bool) (a : Mat) (m : ℕ) :
    mass (divide x l a m)≤3^m*mass a := by
  induction m with
  | zero => simp [divide]
  | succ m ih =>
    rw [divide,pow_succ',mul_assoc]
    exact (step_mass _ x l m 2 1 1 (by decide)).trans (Nat.mul_le_mul_left 3 ih)

theorem divide_cap (x l : Bool) {a : Mat} (ha : mass a<2^330) {m : ℕ} (hm : m≤deg x) :
    mass (divide x l a m)≤2^399 :=
  (divide_bound x l a m).trans ((Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (hm.trans (deg_max x)))
    ha.le).trans (by decide +kernel))

theorem divide_word (x l : Bool) {a : Mat} (ha : mass a<2^330) {m : ℕ} (hm : m≤deg x) :
    split x l (word a) m=word (divide x l a m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let b := divide x l a m
    have hb : ∀i,b i<B := fun i=>lt_of_le_of_lt ((mass_le b i).trans
      (divide_cap x l ha (by omega))) (by decide +kernel)
    rw [split,ih (by omega),divide,word_step,word_move _ _ _ (show m<deg x by omega)]
    have he := word_select hb x l (m:=m) (by omega)
    have hs := word_split b x l m
    change _=2*word (select x l m b)+_+_
    unfold b at *
    cases l <;> simp only [one_mul,Bool.false_eq_true,if_false,if_true] at he ⊢ <;>
      simp only [←he] <;> omega

theorem branch_bound (x l neg : Bool) {a : Mat} (ha : mass a<2^330) :
    ∀p,branch x l neg a p<B := by
  have h₁ := divide_cap x l ha (m:=deg x) le_rfl
  have h₂ := round_mass (deg x) neg (divide x l a (deg x))
  intro p
  apply lt_of_le_of_lt (mass_le _ _)
  unfold branch
  rw [B_eq,K]
  cases x <;> norm_num [deg] at h₁ h₂ ⊢ <;> omega

theorem branch_word (x l neg : Bool) {a : Mat} (ha : mass a<2^330) :
    child x l neg (word a)=word (branch x l neg a) := by
  rw [child,divide_word _ _ ha le_rfl]
  exact word_shrink neg (deg_max x) (fun i=>(mass_le _ i).trans (divide_cap x l ha le_rfl))

#print axioms rounded
#print axioms seed
#print axioms prep
#print axioms divide
#print axioms branch
#print axioms rd_bound
#print axioms round_mass
#print axioms deg_max
#print axioms seed_bound
#print axioms seed_word
#print axioms prep_bound
#print axioms prep_word
#print axioms divide_bound
#print axioms divide_cap
#print axioms divide_word
#print axioms branch_bound
#print axioms branch_word

end KuramotoCore.Round12.SmallSign
