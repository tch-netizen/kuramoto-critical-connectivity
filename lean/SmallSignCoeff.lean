import SmallSignDefs

namespace KuramotoCore.Round12.SmallSign

def scale : ℤ := 10^24

theorem scale_pos : 0<scale := by decide +kernel

structure Iv where
  lo : ℤ
  hi : ℤ

def Iv.Has (i : Iv) (x : ℝ) : Prop :=
  (i.lo:ℝ)≤x*scale ∧ x*scale≤(i.hi:ℝ)

def Iv.add (a b : Iv) : Iv := ⟨a.lo+b.lo,a.hi+b.hi⟩
def Iv.neg (a : Iv) : Iv := ⟨-a.hi,-a.lo⟩

def Iv.lower (a b : Iv) : ℤ := min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))
def Iv.upper (a b : Iv) : ℤ := max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))
def Iv.mul (a b : Iv) : Iv := ⟨a.lower b/scale,-((-a.upper b)/scale)⟩
def Iv.num (n : ℕ) : Iv := ⟨n*scale,n*scale⟩
def Iv.rat (n : ℤ) (d : ℕ) : Iv := ⟨(n*scale)/d,-((-n*scale)/d)⟩

variable {x y : ℝ} {a b : Iv}

theorem Iv.Has.add (ha : a.Has x) (hb : b.Has y) : (a.add b).Has (x+y) := by
  simp only [Iv.Has,Iv.add,Int.cast_add,add_mul]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem Iv.Has.neg (ha : a.Has x) : a.neg.Has (-x) := by
  simp only [Iv.Has,Iv.neg,Int.cast_neg,neg_mul]
  exact ⟨neg_le_neg ha.2,neg_le_neg ha.1⟩

private theorem clamp (l h u z : ℝ) (hu : l≤u ∧ u≤h) :
    min (l*z) (h*z)≤u*z ∧ u*z≤max (l*z) (h*z) := by
  rcases le_total 0 z with hz|hz
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hu.1 hz),
      (mul_le_mul_of_nonneg_right hu.2 hz).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hu.2 hz),
      (mul_le_mul_of_nonpos_right hu.1 hz).trans (le_max_left _ _)⟩

theorem Iv.Has.bounds (ha : a.Has x) (hb : b.Has y) :
    (a.lower b:ℝ)≤(x*scale)*(y*scale) ∧
    (x*scale)*(y*scale)≤(a.upper b:ℝ) := by
  have h := clamp _ _ _ (y*scale) ha
  have f := clamp _ _ _ (a.lo:ℝ) hb
  have g := clamp _ _ _ (a.hi:ℝ) hb
  simp only [mul_comm _ (a.lo:ℝ)] at f
  simp only [mul_comm _ (a.hi:ℝ)] at g
  simp only [Iv.lower,Iv.upper,Int.cast_min,Int.cast_max,Int.cast_mul]
  exact ⟨(min_le_min f.1 g.1).trans h.1,h.2.trans (max_le_max f.2 g.2)⟩

theorem floor_div (n d : ℤ) (hd : 0<d) : ((n/d:ℤ):ℝ)*d≤(n:ℝ) := by
  exact_mod_cast Int.ediv_mul_le n hd.ne'

theorem Iv.Has.mul (ha : a.Has x) (hb : b.Has y) : (a.mul b).Has (x*y) := by
  have hp : 0<(scale:ℝ) := by exact_mod_cast scale_pos
  have h := ha.bounds hb
  have h₁ := floor_div (a.lower b) scale scale_pos
  have h₂ := floor_div (-(a.upper b)) scale scale_pos
  rw [Int.cast_neg] at h₂
  simp only [Iv.Has,Iv.mul,Int.cast_neg]
  constructor
  · apply le_of_mul_le_mul_right _ hp
    linarith only [h₁,h.1]
  · apply le_of_mul_le_mul_right _ hp
    linarith only [h₂,h.2]

theorem Iv.num_has (n : ℕ) : (num n).Has n := by
  simp [num,Has]

theorem Iv.rat_has (n : ℤ) (d : ℕ) : (rat n d).Has (n/d) := by
  by_cases hd : d=0
  · subst d
    simp [rat,Has]
  have hp : (0:ℤ)<d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hq : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have h₁ := floor_div (n*scale) d hp
  have h₂ := floor_div (-n*scale) d hp
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_neg] at h₁ h₂
  simp only [Has,rat,Int.cast_neg]
  rw [div_mul_eq_mul_div,le_div_iff₀ hq,div_le_iff₀ hq]
  exact ⟨h₁,by linarith only [h₂]⟩

structure Coeff where
  val : ℝ
  box : Iv
  fit : box.Has val

noncomputable section

variable (u v : Coeff)

def Coeff.rat (n : ℤ) (d : ℕ) : Coeff := ⟨n/d,Iv.rat n d,Iv.rat_has n d⟩

instance (n : ℕ) : OfNat Coeff n := ⟨⟨n,Iv.num n,Iv.num_has n⟩⟩
instance : Add Coeff := ⟨fun a b=>⟨a.val+b.val,a.box.add b.box,a.fit.add b.fit⟩⟩
instance : Neg Coeff := ⟨fun a=>⟨-a.val,a.box.neg,a.fit.neg⟩⟩
instance : Sub Coeff := ⟨fun a b=>a+(-b)⟩
instance : Mul Coeff := ⟨fun a b=>⟨a.val*b.val,a.box.mul b.box,a.fit.mul b.fit⟩⟩
def Coeff.pw (a : Coeff) : ℕ → Coeff
  | 0 => 1
  | n+1 => pw a n*a
instance : Pow Coeff ℕ := ⟨Coeff.pw⟩

@[simp] theorem Coeff.val_rat (n : ℤ) (d : ℕ) : (rat n d).val=(n:ℝ)/d := rfl
@[simp] theorem Coeff.val_num (n : ℕ) :
    (no_index (OfNat.ofNat n : Coeff)).val=(n:ℝ) := rfl
@[simp] theorem Coeff.val_add : (u+v).val=u.val+v.val := rfl
@[simp] theorem Coeff.val_sub : (u-v).val=u.val-v.val := by
  change u.val+ -v.val=u.val-v.val
  rw [sub_eq_add_neg]
@[simp] theorem Coeff.val_neg : (-u).val= -u.val := rfl
@[simp] theorem Coeff.val_mul : (u*v).val=u.val*v.val := rfl
@[simp] theorem Coeff.val_pow (n : ℕ) : (u^n).val=u.val^n := by
  induction n with
  | zero => change (1:Coeff).val=_; simp
  | succ n ih => rw [show u^(n+1)=u^n*u by rfl,val_mul,ih,pow_succ]

end

#print axioms scale
#print axioms scale_pos
#print axioms Iv
#print axioms Iv.Has
#print axioms Iv.add
#print axioms Iv.neg
#print axioms Iv.lower
#print axioms Iv.upper
#print axioms Iv.mul
#print axioms Iv.num
#print axioms Iv.rat
#print axioms Iv.Has.add
#print axioms Iv.Has.neg
#print axioms Iv.Has.bounds
#print axioms floor_div
#print axioms Iv.Has.mul
#print axioms Iv.num_has
#print axioms Iv.rat_has
#print axioms Coeff
#print axioms Coeff.rat
#print axioms Coeff.pw
#print axioms Coeff.val_rat
#print axioms Coeff.val_num
#print axioms Coeff.val_add
#print axioms Coeff.val_sub
#print axioms Coeff.val_neg
#print axioms Coeff.val_mul
#print axioms Coeff.val_pow

end KuramotoCore.Round12.SmallSign
