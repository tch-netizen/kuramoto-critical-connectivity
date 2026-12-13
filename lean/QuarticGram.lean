import QuarticGramSymmetry

namespace KuramotoCore.Round12.Quartic

variable {α : Type}

def columnHead (x : α × List ℤ) := (x.1,x.2.headD 0)
def columnTail (x : α × List ℤ) := (x.1,x.2.tail)

theorem entry_split (K : α → α → ℝ) (x y : α × List ℤ) :
    entry K x y = (x.2.headD 0:ℝ) * (y.2.headD 0:ℝ) * K x.1 y.1 +
      entry K (columnTail x) (columnTail y) := by
  simp only [entry,columnTail]
  rw [dot_succ,Int.cast_add,Int.cast_mul,add_mul]

theorem gramValue_split (K : α → α → ℝ) (l : List (α × List ℤ)) :
    gramValue K l = ((l.map columnHead).map (fun x =>
      ((l.map columnHead).map (fun y => (x.2:ℝ)*(y.2:ℝ)*K x.1 y.1)).sum)).sum +
        gramValue K (l.map columnTail) := by
  unfold gramValue
  simp only [List.map_map,Function.comp_def,columnHead]
  rw [← list_sum_split]
  congr 1
  apply List.map_congr_left
  intro x _
  rw [← list_sum_split]
  congr 1
  apply List.map_congr_left
  intro y _
  exact entry_split K x y

theorem gramValue_nonneg (K : α → α → ℝ)
    (hp : ∀ w : List (α × ℤ), 0 ≤ (w.map (fun x =>
      (w.map (fun y => (x.2:ℝ)*(y.2:ℝ)*K x.1 y.1)).sum)).sum)
    (n : ℕ) (l : List (α × List ℤ)) (hl : ∀ x ∈ l, x.2.length ≤ n) :
    0 ≤ gramValue K l := by
  induction n generalizing l with
  | zero =>
    have he : gramValue K l = 0 := by
      unfold gramValue
      have hm : l.map (fun x => (l.map (entry K x)).sum) = l.map (fun _ => (0:ℝ)) := by
        apply List.map_congr_left
        rintro ⟨i,u⟩ hi
        have hu : u.length ≤ 0 := hl _ hi
        have hn : u = [] := List.length_eq_zero_iff.mp (by omega)
        subst u
        have hy : l.map (entry K (i,[])) = l.map (fun _ => (0:ℝ)) := by
          apply List.map_congr_left
          intro y _
          simp [entry,dot]
        simp [hy]
      simp [hm]
    exact he.ge
  | succ n ih =>
    rw [gramValue_split]
    apply add_nonneg (hp _)
    apply ih
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    have hh := hl x hx
    simp only [columnTail,List.length_tail]
    omega

theorem eval_gram_nonneg (v : Raw → ℝ) (f : α → α → ℤ → Form)
    (l : List (α × List ℤ)) (K : α → α → ℝ)
    (hf : ∀ i j z, eval v (f i j z) = (z:ℝ)*K i j)
    (hs : ∀ i j, K i j = K j i)
    (hp : ∀ w : List (α × ℤ), 0 ≤ (w.map (fun x =>
      (w.map (fun y => (x.2:ℝ)*(y.2:ℝ)*K x.1 y.1)).sum)).sum) :
    0 ≤ eval v (gram f l) := by
  rw [eval_gram v f l K hf hs]
  refine gramValue_nonneg K hp (l.map (fun x => x.2.length)).sum l ?_
  intro x hx
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with h|h
    · subst x
      exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

end KuramotoCore.Round12.Quartic

#print axioms KuramotoCore.Round12.Quartic.eval_gram_nonneg
