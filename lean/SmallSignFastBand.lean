import SmallSignFastWord

namespace KuramotoCore.Round12.SmallSign
namespace Fast
open Finset
noncomputable section

theorem unit_pos : 0<unit := by decide +kernel

theorem unit_pos_real : 0<(unit:ℝ) := by exact_mod_cast unit_pos

structure Band where
  lo : Vec
  hi : Vec
  val : U→ℝ
  lower (i : U) : (lo i:ℝ) ≤ unit*val i
  upper (i : U) : unit*val i ≤ (hi i:ℝ)


variable (a b : Band)

theorem Band.nonneg (i : U) : 0≤a.val i :=
  nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans (a.lower i)) unit_pos_real

theorem Band.le (i : U) : a.lo i≤a.hi i := by exact_mod_cast (a.lower i).trans (a.upper i)

def Band.ev (x : ℝ) := ∑i,a.val i*x^i.val

def Band.single (j : U) (u v : ℕ) (x : ℝ) (hl : (u:ℝ)≤unit*x) (hh : unit*x≤(v:ℝ)) :
    Band where
  lo i := if j=i then u else 0
  hi i := if j=i then v else 0
  val i := if j=i then x else 0
  lower i := by split <;> simp [hl]
  upper i := by split <;> simp [hh]

def Band.add : Band where
  lo i := a.lo i+b.lo i
  hi i := a.hi i+b.hi i
  val i := a.val i+b.val i
  lower i := by simpa only [Nat.cast_add,mul_add] using add_le_add (a.lower i) (b.lower i)
  upper i := by simpa only [Nat.cast_add,mul_add] using add_le_add (a.upper i) (b.upper i)

theorem Band.single_ev {j : U} {u v : ℕ} {x : ℝ} {hl hh} (r : ℝ) :
    (Band.single j u v x hl hh).ev r=x*r^j.val := by
  simp [Band.ev,Band.single,ite_mul]

theorem Band.add_ev (x : ℝ) : (a.add b).ev x=a.ev x+b.ev x := by
  simp only [Band.add,Band.ev,add_mul,sum_add_distrib]

theorem Band.limited_lower {d : ℕ} (h : Limited a.hi d) : Limited a.lo d := by
  intro i hi
  exact Nat.eq_zero_of_le_zero ((a.le i).trans_eq (h i hi))

theorem Band.limited_val {d : ℕ} (h : Limited a.hi d) (i : U) (hi : d < i.val) :
    a.val i=0 := by
  have hu : (unit:ℝ)*a.val i≤0 := by simpa only [h i hi,Nat.cast_zero] using a.upper i
  exact le_antisymm (nonpos_of_mul_nonpos_right hu unit_pos_real) (a.nonneg i)

def Band.times (k : U) : ℝ :=
  ∑i : U, ∑j : U, if i.val+j.val=k.val then a.val i*b.val j else 0

theorem Band.times_lower (k : U) :
    (conv a.lo b.lo k:ℝ)≤(unit:ℝ)^2*a.times b k := by
  simp only [conv,Band.times,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  split
  · rw [Nat.cast_mul]
    exact (mul_le_mul (a.lower i) (b.lower j) (Nat.cast_nonneg _)
      (mul_nonneg unit_pos_real.le (a.nonneg i))).trans_eq (by ring)
  · simp

theorem Band.times_upper (k : U) :
    (unit:ℝ)^2*a.times b k≤(conv a.hi b.hi k:ℝ) := by
  simp only [conv,Band.times,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  split
  · rw [Nat.cast_mul]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul (a.upper i) (b.upper j)
      (mul_nonneg unit_pos_real.le (b.nonneg j)) (Nat.cast_nonneg _))
  · simp

theorem Band.times_eq {d e : ℕ} (ha : Limited a.hi d) (hb : Limited b.hi e)
    (h : d+e≤20) (x : ℝ) :
    ∑k,a.times b k*x^k.val=a.ev x*b.ev x := by
  simp only [Band.times,Band.ev,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases h₁ : d < i.val
  · simp [a.limited_val ha i h₁]
  by_cases h₂ : e < j.val
  · simp [b.limited_val hb j h₂]
  let k : U := ⟨i.val+j.val,by omega⟩
  rw [sum_eq_single k]
  · simp only [k,if_true,pow_add]
    ring
  · intro p _ hp
    have : i.val+j.val≠p.val := fun he=>hp (Fin.ext he.symm)
    simp [this]
  · simp


end

#print axioms unit_pos
#print axioms unit_pos_real
#print axioms Band
#print axioms Band.nonneg
#print axioms Band.le
#print axioms Band.ev
#print axioms Band.single
#print axioms Band.add
#print axioms Band.single_ev
#print axioms Band.add_ev
#print axioms Band.limited_lower
#print axioms Band.limited_val
#print axioms Band.times
#print axioms Band.times_lower
#print axioms Band.times_upper
#print axioms Band.times_eq

end Fast
end KuramotoCore.Round12.SmallSign
