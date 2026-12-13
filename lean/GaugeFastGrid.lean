import GaugeFastLane

namespace KuramotoCore.Round12.Quartic.Gauge.Fast.Wide

section
variable {α β : Type}

theorem lin_swap (u : List (α × ℤ)) (v : List (β × ℤ)) (K : α → β → ℝ) :
    lin u (fun x => lin v (K x)) = lin v (fun y => lin u (fun x => K x y)) := by
  induction u with
  | nil => simp [lin]
  | cons a u ih =>
    simp only [lin_cons,lin_add,lin_mul,ih]

theorem lin_outer (l : List α) (w : List (β × ℤ)) (f : β → α → ℝ) :
    lin w (fun i => (l.map (f i)).sum) = (l.map (fun x => lin w (fun i => f i x))).sum := by
  induction l with
  | nil => simp [lin]
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,lin_add,ih]

theorem lin_flat (l : List α) (w : α → List (β × ℤ)) (f : β → ℝ) :
    lin (l.flatMap w) f = (l.map (fun x => lin (w x) f)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.flatMap_cons,List.map_cons,List.sum_cons]
    unfold lin at *
    rw [List.map_append,List.sum_append,ih]

noncomputable def grid (l : List α) (K : α → α → ℝ) : ℝ :=
  (l.map (fun x => (l.map (K x)).sum)).sum

theorem grid_add (l : List α) (K L : α → α → ℝ) :
    grid l (fun x y => K x y + L x y) = grid l K + grid l L := by
  unfold grid
  simp only [list_sum_split]

theorem grid_bil (l : List α) (w : α → List (β × ℤ)) (K : β → β → ℝ) :
    grid l (fun a b => lin (w a) (fun i => lin (w b) (K i))) =
      bil (l.flatMap w) K := by
  rw [bil,lin_flat]
  simp only [lin_flat,lin_outer,grid]

end

def rowHead (a : Column) : List (Pair × ℤ) :=
  (digits (a.2.headD (0,0))).map fun p => (atIndex a.1 p.1,p.2)

def rowTail (a : Column) : Column := (a.1,a.2.tail)

theorem band_split (K : Pair → Pair → ℝ) (a b : Column) :
    band K a b = lin (rowHead a) (fun i => lin (rowHead b) (K i)) +
      band K (rowTail a) (rowTail b) := by
  rcases a with ⟨j,l⟩
  rcases b with ⟨k,m⟩
  cases l <;> cases m <;>
    simp [band,cross,rowHead,rowTail,digits,unpack,lin,Function.comp_def,List.headD]

theorem band_symm {K : Pair → Pair → ℝ} (hp : Positive K) (a b : Column) :
    band K a b = band K b a := by
  rcases a with ⟨j,l⟩
  rcases b with ⟨k,m⟩
  induction l generalizing m with
  | nil => cases m <;> rfl
  | cons x l ih =>
    cases m with
    | nil => rfl
    | cons y m =>
      rw [band_split,band_split K (k,y::m),lin_swap]
      rw [show (fun y => lin (rowHead (j,x::l)) (fun x => K x y)) =
        (fun y => lin (rowHead (j,x::l)) (K y)) by
          funext y
          congr 1
          funext x
          exact hp.symm x y]
      congr 1
      exact ih m

theorem grid_nonneg_aux {K : Pair → Pair → ℝ} (hp : Positive K) (n : ℕ)
    (l : List Column) (hl : ∀ a ∈ l, a.2.length ≤ n) : 0 ≤ grid l (band K) := by
  induction n generalizing l with
  | zero =>
    have h (a : Column) (ha : a ∈ l) : band K a = fun _ => 0 := by
      funext b
      have ht := hl a ha
      have he : a.2 = [] := List.length_eq_zero_iff.mp (by omega)
      unfold band
      rw [he]
      cases b.2 <;> rfl
    unfold grid
    apply List.sum_nonneg
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    simp [h a ha]
  | succ n ih =>
    have he : band K = (fun a b => lin (rowHead a) (fun i => lin (rowHead b) (K i)) +
        band K (rowTail a) (rowTail b)) := by
      funext a b
      exact band_split K a b
    rw [he,grid_add,grid_bil]
    apply add_nonneg (hp.pos _)
    have ht : ∀ b ∈ l.map rowTail, b.2.length ≤ n := by
      intro b hb
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
      have := hl a ha
      simp only [rowTail,List.length_tail]
      omega
    simpa only [grid,List.map_map,Function.comp_def] using ih (l.map rowTail) ht

theorem grid_nonneg {K : Pair → Pair → ℝ} (hp : Positive K) (l : List Column) :
    0 ≤ grid l (band K) := by
  refine grid_nonneg_aux hp (l.map (fun a => a.2.length)).sum l ?_
  intro a ha
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp ha with h|h
    · subst a
      exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

end KuramotoCore.Round12.Quartic.Gauge.Fast.Wide

#print axioms KuramotoCore.Round12.Quartic.Gauge.Fast.Wide.grid_nonneg
#print axioms KuramotoCore.Round12.Quartic.Gauge.Fast.Wide.band_symm
