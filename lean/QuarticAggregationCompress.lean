import QuarticAggregation
import QuarticGramDefs

namespace KuramotoCore.Round12.Quartic

def Dominates (l r : Form) : Prop :=
  ∀ val : Key → ℝ, (∀ k, |val k| ≤ 1) → val (false,0,0,0,0) = 1 →
    eval (val ∘ norm) l ≤ eval (val ∘ norm) r

theorem Dominates.refl (l : Form) : Dominates l l :=
  fun _ _ _ => le_rfl

theorem Dominates.trans {l m r : Form} (hl : Dominates l m) (hr : Dominates m r) :
    Dominates l r := fun v hv h0 => (hl v hv h0).trans (hr v hv h0)

theorem Dominates.append {l₁ l₂ r₁ r₂ : Form} (h₁ : Dominates l₁ r₁) (h₂ : Dominates l₂ r₂) :
    Dominates (l₁++l₂) (r₁++r₂) := by
  intro v hv h0
  rw [eval_append,eval_append]
  exact add_le_add (h₁ v hv h0) (h₂ v hv h0)

theorem Dominates.lt_zero {l r : Form} (hr : Dominates l r) (hc : check r = true)
    {val : Key → ℝ} (hv : ∀ k, |val k| ≤ 1) (h0 : val (false,0,0,0,0) = 1) :
    eval (val ∘ norm) l < 0 :=
  (hr val hv h0).trans_lt (check_lt_zero hc hv h0)

def negateForm (r : Form) : Form := r.map (fun x => (-x.1,x.2))

theorem eval_negate (v : Raw → ℝ) (r : Form) :
    eval v (negateForm r) = -eval v r := by
  induction r with
  | nil => simp [negateForm]
  | cons x r ih =>
    rw [show negateForm (x::r) = (-x.1,x.2)::negateForm r from rfl,
      eval_cons,eval_cons,ih]
    simp only [Int.cast_neg]
    ring

def compress (l r : Form) : Bool := decide ((Table.ofForm (l++negateForm r)).upper ≤ 0)

theorem compress_sound {l r : Form} (hc : compress l r = true) : Dominates l r := by
  intro v hv h0
  have h : (Table.ofForm (l++negateForm r)).upper ≤ 0 := of_decide_eq_true hc
  have he := (eval_le_upper hv h0 (l++negateForm r)).trans (by exact_mod_cast h :
    ((Table.ofForm (l++negateForm r)).upper:ℝ) ≤ 0)
  rw [eval_append,eval_negate] at he
  linarith only [he]

variable {α : Type}

def gramPrefix (f : α → α → ℤ → Form) : ℕ → List (α × List ℤ) → Form
  | n+1,x::l => f x.1 x.1 (dot x.2 x.2) ++ gramOff f x l ++ gramPrefix f n l
  | _,_ => []

theorem gram_split (f : α → α → ℤ → Form) (n : ℕ) (l : List (α × List ℤ)) :
    gram f l = gramPrefix f n l ++ gram f (l.drop n) := by
  induction n generalizing l with
  | zero => simp [gramPrefix]
  | succ n ih =>
    cases l with
    | nil => simp [gram,gramPrefix]
    | cons x l =>
      rw [gram,gramPrefix,List.drop_succ_cons,ih]
      simp only [List.append_assoc]

theorem Dominates.gram_split {f : α → α → ℤ → Form} {n : ℕ} {l : List (α × List ℤ)}
    {r s : Form} (h : Dominates (gramPrefix f n l) r)
    (k : Dominates (gram f (l.drop n)) s) : Dominates (gram f l) (r++s) := by
  rw [Quartic.gram_split f n l]
  exact h.append k

end KuramotoCore.Round12.Quartic

#print axioms KuramotoCore.Round12.Quartic.compress_sound
#print axioms KuramotoCore.Round12.Quartic.Dominates.gram_split
