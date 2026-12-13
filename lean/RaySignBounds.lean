import RaySignStep

namespace KuramotoCore.Round12.RaySign
open Finset

/-- Coefficient arrays for the proof of correctness. -/
def rounded (d : ℕ) (neg : Bool) (a : Mat) : Mat := fun i=>rd d neg (a i)

def seed (x neg : Bool) (a : Mat) : ℕ → Mat
  | 0 => a
  | m+1 => rounded 16 neg (step x true m 50000 50000 20711 (seed x neg a m))

def scaled (a : Mat) : Mat := fun p=>2^24*a p
def prep (neg : Bool) (a : Mat) : Mat :=
  seed false neg (seed true neg (scaled a) 24) 24

def divide (x l : Bool) (a : Mat) : ℕ → Mat
  | 0 => a
  | m+1 => step x l m 2 1 1 (divide x l a m)

def branch (x l neg : Bool) (a : Mat) : Mat :=
  rounded 24 neg (divide x l a 24)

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
    2^d*mass (rounded d neg a)≤mass a+2^d*625 := by
  have hh := sum_le_sum (s:=univ) (fun i _=>rd_bound d neg (a i))
  simp only [←mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
    smul_eq_mul] at hh
  rw [mul_comm _ 625]
  exact hh

theorem seed_bound (x neg : Bool) (a : Mat) (m : ℕ) :
    mass (seed x neg a m)+625≤2^m*(mass a+625) := by
  induction m with
  | zero => simp [seed]
  | succ m ih =>
    let b := seed x neg a m
    have h := step_mass b x true m 50000 50000 20711 (by decide)
    have g := round_mass 16 neg (step x true m 50000 50000 20711 b)
    rw [seed,pow_succ',mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_left 2 ih)
    change mass (rounded 16 neg (step x true m 50000 50000 20711 b))+625≤2*(mass b+625)
    omega

theorem seed_word (x neg : Bool) {a : Mat} (ha : mass a+625≤2^175)
    {m : ℕ} (hm : m≤24) : init x neg (word a) m=word (seed x neg a m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let b := seed x neg a m
    have hu : mass b≤2^199 := by
      have h := seed_bound x neg a m
      have g := Nat.mul_le_mul (Nat.pow_le_pow_right (show 0<2 by decide) (show m≤24 by omega)) ha
      exact le_trans (Nat.le_add_right _ _) (le_trans h g)
    have hb : ∀i,b i<B := fun i=>lt_of_le_of_lt ((mass_le b i).trans hu) (by decide +kernel)
    have hc (i : Idx) : step x true m 50000 50000 20711 b i≤2^239 :=
      (mass_le _ _).trans ((step_mass b x true m 50000 50000 20711 (by decide)).trans
        ((Nat.mul_le_mul_left _ hu).trans (by decide +kernel)))
    rw [init,ih (by omega),seed]
    change shrink 16 neg _=word (rounded 16 neg (step x true m 50000 50000 20711 b))
    rw [show word (rounded 16 neg (step x true m 50000 50000 20711 b))=
      shrink 16 neg (word (step x true m 50000 50000 20711 b)) from
      (word_shrink neg (by decide) hc).symm]
    apply congrArg (shrink 16 neg)
    rw [word_step,word_move _ _ _ (show m<24 by omega),word_select hb _ _ (show m<24 by omega)]
    simp only [if_true,Nat.shiftLeft_eq]
    unfold b
    ring

theorem prep_bound {a : Mat} (ha : mass a<2^125) (neg : Bool) :
    mass (prep neg a)≤2^198 := by
  have h : mass (scaled a)+625≤2^150 := by
    simp only [mass,scaled,←mul_sum] at *
    omega
  have g := seed_bound true neg (scaled a) 24
  have k := seed_bound false neg (seed true neg (scaled a) 24) 24
  unfold prep
  omega

theorem prep_word {a : Mat} (ha : mass a<2^125) (neg : Bool) :
    start neg (word a)=word (prep neg a) := by
  have h : mass (scaled a)+625≤2^150 := by
    simp only [mass,scaled,←mul_sum] at *
    omega
  have g := seed_bound true neg (scaled a) 24
  have he : word a <<< 24=word (scaled a) := by unfold scaled; rw [Nat.shiftLeft_eq,word_smul,mul_comm]
  rw [start,he,seed_word _ _ (by omega) le_rfl,seed_word _ _ (by omega) le_rfl]
  rfl

theorem divide_bound (x l : Bool) (a : Mat) (m : ℕ) :
    mass (divide x l a m)≤3^m*mass a := by
  induction m with
  | zero => simp [divide]
  | succ m ih =>
    rw [divide,pow_succ',mul_assoc]
    exact (step_mass _ x l m 2 1 1 (by decide)).trans (Nat.mul_le_mul_left 3 ih)

theorem divide_cap (x l : Bool) {a : Mat} (ha : mass a<2^200) {m : ℕ} (hm : m≤24) :
    mass (divide x l a m)≤2^239 :=
  (divide_bound x l a m).trans ((Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hm)
    ha.le).trans (by decide +kernel))

theorem divide_word (x l : Bool) {a : Mat} (ha : mass a<2^200) {m : ℕ} (hm : m≤24) :
    split x l (word a) m=word (divide x l a m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let b := divide x l a m
    have hb : ∀i,b i<B := fun i=>lt_of_le_of_lt ((mass_le b i).trans
      (divide_cap x l ha (by omega))) (by decide +kernel)
    rw [split,ih (by omega),divide,word_step,word_move _ _ _ (show m<24 by omega)]
    have he := word_select hb x l (m:=m) (by omega)
    have hs := word_split b x l m
    change _=2*word (select x l m b)+_+_
    unfold b at *
    cases l <;> simp only [one_mul,Bool.false_eq_true,if_false,if_true] at he ⊢ <;>
      simp only [←he] <;> omega

theorem branch_bound (x l neg : Bool) {a : Mat} (ha : mass a<2^200) :
    ∀p,branch x l neg a p<B := by
  have h₁ := divide_cap x l ha (m:=24) le_rfl
  have h₂ := round_mass 24 neg (divide x l a 24)
  intro p
  apply lt_of_le_of_lt (mass_le _ _)
  unfold branch
  rw [B_eq,K]
  omega

theorem branch_word (x l neg : Bool) {a : Mat} (ha : mass a<2^200) :
    child x l neg (word a)=word (branch x l neg a) := by
  rw [child,divide_word _ _ ha le_rfl]
  exact word_shrink neg le_rfl (fun i=>(mass_le _ i).trans (divide_cap x l ha le_rfl))

#print axioms rounded
#print axioms seed
#print axioms scaled
#print axioms prep
#print axioms divide
#print axioms branch
#print axioms rd_bound
#print axioms round_mass
#print axioms seed_bound
#print axioms seed_word
#print axioms prep_bound
#print axioms prep_word
#print axioms divide_bound
#print axioms divide_cap
#print axioms divide_word
#print axioms branch_bound
#print axioms branch_word

end KuramotoCore.Round12.RaySign
