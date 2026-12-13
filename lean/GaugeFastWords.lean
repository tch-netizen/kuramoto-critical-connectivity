import GaugeFastInjective

namespace KuramotoCore.Round12.Quartic.Gauge.Fast.Wide

def unpack : ℕ → ℕ → List (ℕ × ℤ)
  | 0,_ => []
  | k+1,n => (pos n,digit n)::unpack k (step n)

def digits (w : Word) := unpack w.1 w.2

def cap : ℤ := 604462909807314587353088

theorem digit_bound (n : ℕ) : |digit n| ≤ cap := by
  unfold digit cap
  rw [abs_le]
  omega

theorem encode_word (k n : ℕ) :
    Rep (cap*k) (packAux k n).1 (fun v => lin (unpack k n) (fun i => v (loc i))) ∧
    Rep (cap*k) (packAux k n).2 (fun v => lin (unpack k n) (fun i => v (115-loc i))) := by
  induction k generalizing n with
  | zero =>
    simp only [packAux,unpack,lin_nil,Nat.cast_zero,mul_zero]
    exact ⟨.zero le_rfl,.zero le_rfl⟩
  | succ k ih =>
    simp only [packAux,unpack,lin_cons,Nat.cast_succ]
    obtain ⟨hx,hy⟩ := ih (step n)
    have hh : |digit n| + cap*k ≤ cap*((k:ℤ)+1) := by linarith only [digit_bound n]
    exact ⟨((Rep.mono (digit n) (loc (pos n))).add hx).weaken hh,
      ((Rep.mono (digit n) (115-loc (pos n))).add hy).weaken hh⟩

def mass : List Word → List Word → ℤ
  | x::l,y::m => (cap*x.1)*(cap*y.1)+mass l m
  | _,_ => 0

noncomputable def cross (g : ℕ → ℕ → ℝ) : List Word → List Word → ℝ
  | x::l,y::m =>
    lin (digits x) (fun i => lin (digits y) (g i)) + cross g l m
  | _,_ => 0

theorem paired_rep (l m : List Word) :
    Rep (mass l m) (paired l m)
      (fun v => cross (fun i j => v (loc i+(115-loc j))) l m) := by
  induction l generalizing m with
  | nil => cases m <;> exact .zero le_rfl
  | cons x l ih =>
    cases m with
    | nil => exact .zero le_rfl
    | cons y m =>
      exact (((encode_word x.1 x.2).1).mul ((encode_word y.1 y.2).2)).add (ih m)

abbrev Output := List (ℕ × ℤ)

def magnitude : Output → ℤ
  | [] => 0
  | p::l => |p.2|+magnitude l

def encoded : Output → ℤ
  | [] => 0
  | p::l => p.2*radix^p.1+encoded l

theorem output_rep (z : Output) : Rep (magnitude z) (encoded z) (lin z) := by
  induction z with
  | nil =>
    change Rep 0 0 (fun _ => 0)
    exact .zero le_rfl
  | cons x l ih =>
    exact (Rep.mono x.2 x.1).add ih

def valid (l m : List Word) (z : Output) : Bool :=
  decide (mass l m + magnitude z < radix) && decide (paired l m = encoded z)

theorem valid_eq {l m : List Word} {z : Output} (hv : valid l m z = true)
    (v : ℕ → ℝ) :
    cross (fun i j => v (loc i+(115-loc j))) l m = lin z v := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  exact (paired_rep l m).injective (output_rep z) hv.1 hv.2 v

end KuramotoCore.Round12.Quartic.Gauge.Fast.Wide

#print axioms KuramotoCore.Round12.Quartic.Gauge.Fast.Wide.valid_eq
