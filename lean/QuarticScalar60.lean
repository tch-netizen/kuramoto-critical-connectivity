import QuarticBounds60

open scoped BigOperators
noncomputable section
namespace KuramotoCore.Round12.Quartic
open Projective

variable {n : ℕ}
namespace R60

inductive Clause where
  | degree (r : ℕ)
  | force (i j z : ℤ)
  | single (i : ℤ) (hi : Bool) (r : ℕ)
  | double (i : ℤ) (hi : Bool) (j : ℤ) (hj : Bool) (r : ℕ)

def offset (i : ℤ) (hi : Bool) : ℤ := if hi then cap i else 0
def slope (hi : Bool) : ℤ := if hi then -unitScale else unitScale

def scalarForm : Clause → Form
  | .degree r => [(scale*r,true,0,0,0),(-density*r,false,0,0,0)]
  | .force i j z => [(scale*z,true,i,j,i-j+2),(-scale*z,true,i,j,i-j-2)]
  | .single i hi r =>
    [(unitScale*r*offset i hi,false,0,0,0),(unitScale*r*slope hi,false,0,0,2*i)]
  | .double i hi j hj r =>
    [(r*offset i hi*offset j hj,false,0,0,0),
      (r*slope hi*offset j hj,false,0,0,2*i),(r*offset i hi*slope hj,false,0,0,2*j),
      (r*slope hi*slope hj,false,i,i,2*j)]

def factor (θ : Phase n) (i : ℤ) (hi : Bool) : ℝ := offset i hi+slope hi*power θ i

theorem factor_nonneg (θ : Phase n) (hb : Box θ) (i : ℤ) (hi : Bool) : 0≤factor θ i hi := by
  cases hi
  · simp only [factor,offset,slope,Bool.false_eq_true,↓reduceIte,Int.cast_zero,zero_add]
    exact mul_nonneg (by norm_num [unitScale]) (power_nonneg θ i)
  · simp only [factor,offset,slope,↓reduceIte,Int.cast_neg,neg_mul,← sub_eq_add_neg]
    exact sub_nonneg.mpr (hb i)

theorem constant_moment (hn : 0<n) (G : Graph n) (θ : Phase n) :
    moment G θ false 0 0 0=1 := by
  rw [moment,value_norm]
  simpa [rawKey] using value_const hn G θ

theorem scalar_nonnegative (hn : 0<n) (G : Graph n) [DecidableRel G.Adj] {θ : Phase n}
    (hm : IsLocalMinimum G θ) (hd : ∀i,(6929/10000:ℝ)*(n:ℝ)≤(G.degree i:ℝ)+1)
    (hb : Box θ) (c : Clause) : 0≤eval (rawEval G θ) (scalarForm c) := by
  have e0 := constant_moment hn G θ
  cases c with
  | degree r =>
    have h := mul_nonneg (mul_nonneg scale_pos.le (Nat.cast_nonneg (α:=ℝ) r))
      (sub_nonneg.mpr (edge_count_lower hn G θ hd))
    simp only [scalarForm,eval_cons,eval_nil,rawEval_moment,e0,Int.cast_mul,Int.cast_natCast,
      Int.cast_neg,density_eq]
    linarith only [h]
  | force i j z =>
    have hh := sub_eq_zero.mp (force_zero G hm i j)
    simp only [scalarForm,eval_cons,eval_nil,rawEval_moment,hh,Int.cast_mul,Int.cast_neg]
    exact le_of_eq (by ring)
  | single i hi r =>
    have h := mul_nonneg (mul_nonneg (by norm_num [unitScale] : (0:ℝ)≤unitScale)
      (Nat.cast_nonneg (α:=ℝ) r)) (factor_nonneg θ hb i hi)
    simp only [scalarForm,eval_cons,eval_nil,rawEval_moment,e0,moment_power hn G θ,
      Int.cast_mul,Int.cast_natCast]
    unfold factor at h
    linarith only [h]
  | double i hi j hj r =>
    have h := mul_nonneg (Nat.cast_nonneg (α:=ℝ) r)
      (mul_nonneg (factor_nonneg θ hb i hi) (factor_nonneg θ hb j hj))
    simp only [scalarForm,eval_cons,eval_nil,rawEval_moment,e0,moment_power hn G θ,
      moment_square hn G θ,Int.cast_mul,Int.cast_natCast]
    unfold factor at h
    linarith only [h]

theorem scalar_list (hn : 0<n) (G : Graph n) [DecidableRel G.Adj] {θ : Phase n}
    (hm : IsLocalMinimum G θ) (hd : ∀i,(6929/10000:ℝ)*(n:ℝ)≤(G.degree i:ℝ)+1)
    (hb : Box θ) (l : List Clause) : 0≤eval (rawEval G θ) (l.flatMap scalarForm) := by
  induction l with
  | nil => exact le_rfl
  | cons c l ih =>
    rw [List.flatMap_cons,eval_append]
    exact add_nonneg (scalar_nonnegative hn G hm hd hb c) ih

end R60
end KuramotoCore.Round12.Quartic
end

#print axioms KuramotoCore.Round12.Quartic.R60.scalar_list
