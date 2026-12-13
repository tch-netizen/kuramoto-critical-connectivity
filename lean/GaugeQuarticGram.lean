import GaugeQuarticAggregate
import QuarticGram
import QuarticPositive

namespace KuramotoCore.Round12.Quartic.Gauge

variable {α : Type}

def off (f : α → α → ℤ → KeyForm) (x : α × List ℤ) :
    List (α × List ℤ) → KeyForm
  | [] => []
  | y::l => f y.1 x.1 (2*dot y.2 x.2) ++ off f x l

def matrix (f : α → α → ℤ → KeyForm) : List (α × List ℤ) → KeyForm
  | [] => []
  | x::l => f x.1 x.1 (dot x.2 x.2) ++ off f x l ++ matrix f l

theorem eval_off (v : Key → ℝ) (f : α → α → ℤ → KeyForm)
    (K : α → α → ℝ) (hf : ∀i j z,evalKey v (f i j z)=(z:ℝ)*K i j)
    (hp : Positive K) (x : α × List ℤ) (l : List (α × List ℤ)) :
    evalKey v (off f x l) = (l.map (entry K x)).sum +
      (l.map (fun y=>entry K y x)).sum := by
  induction l with
  | nil => simp [off]
  | cons y l ih =>
    rw [off,evalKey_append,hf,ih,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    simp only [entry,hp.symm x.1 y.1,dot_symm x.2 y.2,Int.cast_mul,Int.cast_ofNat]
    ring

theorem eval_matrix (v : Key → ℝ) (f : α → α → ℤ → KeyForm)
    (K : α → α → ℝ) (hf : ∀i j z,evalKey v (f i j z)=(z:ℝ)*K i j)
    (hp : Positive K) (l : List (α × List ℤ)) :
    evalKey v (matrix f l)=gramValue K l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [matrix,evalKey_append,evalKey_append,hf,eval_off v f K hf hp,ih,gramValue_cons]
    unfold entry
    ring

theorem eval_matrix_nonneg (v : Key → ℝ) (f : α → α → ℤ → KeyForm)
    (K : α → α → ℝ) (hf : ∀i j z,evalKey v (f i j z)=(z:ℝ)*K i j)
    (hp : Positive K) (l : List (α × List ℤ)) :
    0≤evalKey v (matrix f l) := by
  rw [eval_matrix v f K hf hp]
  have hp' (w : List (α × ℤ)) := hp.pos w
  simp_rw [bil_formula] at hp'
  refine gramValue_nonneg K hp' (l.map (fun x=>x.2.length)).sum l ?_
  intro x hx
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with h|h
    · subst x
      exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

end KuramotoCore.Round12.Quartic.Gauge

#print axioms KuramotoCore.Round12.Quartic.Gauge.eval_matrix_nonneg
