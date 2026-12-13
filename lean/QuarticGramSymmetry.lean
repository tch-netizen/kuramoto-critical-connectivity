import QuarticGramDefs

namespace KuramotoCore.Round12.Quartic

theorem dot_symm (x y : List ℤ) : dot x y = dot y x := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a x ih =>
    cases y with
    | nil => rfl
    | cons b y => rw [dot,dot,ih,mul_comm a b]

theorem dot_succ (x y : List ℤ) : dot x y =
    x.headD 0*y.headD 0 + dot x.tail y.tail := by
  cases x <;> cases y <;> simp [dot,List.headD]

variable {α : Type}

noncomputable def entry (K : α → α → ℝ) (x y : α × List ℤ) :=
  (dot x.2 y.2:ℝ) * K x.1 y.1

noncomputable def gramValue (K : α → α → ℝ) (l : List (α × List ℤ)) :=
  (l.map (fun x => (l.map (entry K x)).sum)).sum

theorem list_sum_split {β : Type} (l : List β) (f g : β → ℝ) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    ring

theorem gramValue_cons (K : α → α → ℝ) (x : α × List ℤ)
    (l : List (α × List ℤ)) :
    gramValue K (x::l) = entry K x x + (l.map (entry K x)).sum +
      (l.map (fun y => entry K y x)).sum + gramValue K l := by
  unfold gramValue
  simp only [List.map_cons,List.sum_cons]
  rw [list_sum_split]
  ring

theorem eval_gramOff (v : Raw → ℝ) (f : α → α → ℤ → Form)
    (K : α → α → ℝ) (hf : ∀ i j z, eval v (f i j z) = (z:ℝ)*K i j)
    (hs : ∀ i j, K i j = K j i)
    (x : α × List ℤ) (l : List (α × List ℤ)) :
    eval v (gramOff f x l) = (l.map (entry K x)).sum +
      (l.map (fun y => entry K y x)).sum := by
  induction l with
  | nil => simp [gramOff]
  | cons y l ih =>
    rw [gramOff,eval_append,hf,ih,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    simp only [entry,hs x.1 y.1,dot_symm x.2 y.2,Int.cast_mul,Int.cast_ofNat]
    ring

theorem eval_gram (v : Raw → ℝ) (f : α → α → ℤ → Form)
    (l : List (α × List ℤ)) (K : α → α → ℝ)
    (hf : ∀ i j z, eval v (f i j z) = (z:ℝ)*K i j)
    (hs : ∀ i j, K i j = K j i) :
    eval v (gram f l) = gramValue K l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [gram,eval_append,eval_append,hf,eval_gramOff v f K hf hs,ih,gramValue_cons]
    unfold entry
    ring

end KuramotoCore.Round12.Quartic

#print axioms KuramotoCore.Round12.Quartic.eval_gram
