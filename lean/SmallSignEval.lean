import SmallSignBounds

namespace KuramotoCore.Round12.SmallSign
open Finset
set_option exponentiation.threshold 512

def Accepts (a b : Mat) (f : Idx→ℝ) := dot b f≤dot a f

def fac (d n : ℕ) (u v : ℝ) := u^n*v^(d-n)
def hm (X T Y S : ℝ) (p : Idx) := fac 40 p.1.val X T*fac 20 p.2.val Y S
def side (x l : Bool) (u v y z : ℝ) (p : Idx) :=
  fac (deg x) (rank x l p) u v*fac (deg (!x)) (axis (!x) p) y z

/-- Weights after the first m columns have undergone the affine substitution. -/
def adjoint (N c d e m i : ℕ) (u v : ℝ) : ℝ :=
  (e:ℝ)^(i-m)*u^i*v^(m-i)*(c*v+d*u)^(N-max m i)

def stage (x l : Bool) (c d e m : ℕ) (u v y z : ℝ) (p : Idx) :=
  adjoint (deg x) c d e m (rank x l p) u v*fac (deg (!x)) (axis (!x) p) y z

theorem side_X (X T Y S : ℝ) : side true true X T Y S=hm X T Y S := rfl
theorem side_Y (X T Y S : ℝ) : side false true Y S X T=hm X T Y S := by
  funext p
  exact mul_comm _ _

theorem side_rev (x : Bool) (u v y z : ℝ) :
    side x false u v y z=side x true v u y z := by
  funext p
  have hh := axis_lt x p
  simp only [side,rank,Bool.false_eq_true,if_false,if_true,fac,
    show deg x-(deg x-axis x p)=axis x p by omega]
  rw [mul_comm (u^_)]

theorem stage_first (x l : Bool) (c d e : ℕ) (u v y z : ℝ) :
    stage x l c d e 0 u v y z=side x l (e*u) (c*v+d*u) y z := by
  funext p
  simp only [stage,adjoint,side,fac,Nat.sub_zero,Nat.zero_sub,Nat.zero_max,pow_zero,
    mul_one,mul_pow]

theorem stage_last (x l : Bool) (c d e : ℕ) (u v y z : ℝ) :
    stage x l c d e (deg x) u v y z=side x l u v y z := by
  funext p
  have hh := rank_le x l p
  simp only [stage,adjoint,side,fac,max_eq_left hh,Nat.sub_eq_zero_of_le hh,pow_zero,
    Nat.sub_self,mul_one,one_mul]

theorem stage_pos {u v y z : ℝ} (hu : 0≤u) (hv : 0≤v) (hy : 0≤y) (hz : 0≤z)
    (x l : Bool) (c d e m : ℕ) (p : Idx) : 0≤stage x l c d e m u v y z p := by
  unfold stage adjoint fac
  positivity

private theorem next_low {N i m : ℕ} (hi : i≤m) (hm : m < N)
    (c d e : ℕ) (u v : ℝ) :
    c*adjoint N c d e (m+1) i u v+d*adjoint N c d e (m+1) (i+1) u v =
      adjoint N c d e m i u v := by
  have hij : i+1≤m+1 := by omega
  have hk : i≤m+1 := by omega
  simp only [adjoint,Nat.sub_eq_zero_of_le hi,Nat.sub_eq_zero_of_le hk,
    Nat.sub_eq_zero_of_le hij,max_eq_left hi,max_eq_left hk,max_eq_left hij,
    pow_zero,one_mul,show m+1-i=(m-i)+1 by omega,
    show m+1-(i+1)=m-i by omega,show N-m=N-(m+1)+1 by omega,pow_succ]
  ring

private theorem next_high {N i m : ℕ} (hi : m < i) (c d e : ℕ) (u v : ℝ) :
    e*adjoint N c d e (m+1) i u v=adjoint N c d e m i u v := by
  have h₁ : m+1 ≤ i := hi
  simp only [adjoint,Nat.sub_eq_zero_of_le hi.le,Nat.sub_eq_zero_of_le h₁,
    max_eq_right hi.le,max_eq_right h₁,show i-m=i-(m+1)+1 by omega,pow_succ]
  ring

theorem step_eval {m : ℕ} {x : Bool} (hm : m<deg x) (a : Mat) (l : Bool)
    (c d e : ℕ) (u v y z : ℝ) :
    dot (step x l m c d e a) (stage x l c d e (m+1) u v y z)=
      dot a (stage x l c d e m u v y z) := by
  rw [step_dot,dot]
  apply sum_congr rfl
  intro p _
  apply congrArg (fun v : ℝ=>(a p:ℝ)*v)
  by_cases hp : rank x l p≤m
  · simp only [if_pos hp,stage,rank_move (lt_of_le_of_lt hp hm),move_other,
      ←mul_assoc,←add_mul,next_low hp hm]
  · simp only [if_neg hp,stage,←mul_assoc,next_high (lt_of_not_ge hp)]

theorem accepts_round {a b : Mat} {f : Idx→ℝ} (hf : ∀i,0≤f i) (d : ℕ)
    (h : Accepts (rounded d false a) (rounded d true b) f) : Accepts a b f := by
  have ha : ∀i,2^d*rounded d false a i≤a i := by
    intro i
    simp only [rounded,rd,carry,Bool.false_eq_true,if_false,add_zero,mul_comm (2^d)]
    exact Nat.div_mul_le_self _ _
  have hb : ∀i,b i≤2^d*rounded d true b i := by
    intro i
    simp only [rounded,rd,carry,if_true]
    have hq := Nat.mod_lt (b i+low d) (show 0<2^d by positivity)
    have ht := Nat.mod_add_div (b i+low d) (2^d)
    have he := low_add d
    omega
  unfold Accepts dot at *
  apply le_trans _ ((mul_le_mul_of_nonneg_left h (show (0:ℝ)≤2^d by positivity)).trans _)
  · rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb i) (hf i)
  · rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha i) (hf i)

#print axioms Accepts
#print axioms fac
#print axioms hm
#print axioms side
#print axioms adjoint
#print axioms stage
#print axioms side_X
#print axioms side_Y
#print axioms side_rev
#print axioms stage_first
#print axioms stage_last
#print axioms stage_pos
#print axioms step_eval
#print axioms accepts_round

end KuramotoCore.Round12.SmallSign
