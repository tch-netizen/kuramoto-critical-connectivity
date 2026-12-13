import GaugeFastGrid
import GaugeQuarticCertificate

namespace KuramotoCore.Round12.Quartic.Gauge.Fast.Wide

abbrev Cell := Column × Column × ℕ

def triangle : List Column → List Cell
  | [] => []
  | a::l => (a,a,1)::(l.map (fun b => (a,b,2)) ++ triangle l)

def allValid : List Cell → List Output → Bool
  | [],[] => true
  | (a,b,_)::l,o::r => valid a.2 b.2 o && allValid l r
  | _,_ => false

def render (missing : Bool) (s : ℕ) : List Cell → List Output → KeyForm
  | (a,b,d)::l,o::r => pairOut missing (s*d) a.1 b.1 o ++ render missing s l r
  | _,_ => []

noncomputable def score (K : Pair → Pair → ℝ) (p : Cell) :=
  p.2.2 * band K p.1 p.2.1

theorem score_triangle {K : Pair → Pair → ℝ} (hp : Positive K) (l : List Column) :
    ((triangle l).map (score K)).sum = grid l (band K) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hm : (l.map (fun b => score K (a,b,2))).sum =
        (l.map (band K a)).sum + (l.map (fun b => band K b a)).sum := by
      rw [← list_sum_split]
      apply congrArg List.sum
      apply List.map_congr_left
      intro b _
      simp only [score,Nat.cast_ofNat,two_mul,band_symm hp b a]
    rw [triangle,List.map_cons,List.map_append,List.sum_cons,List.sum_append,ih]
    simp only [List.map_map,Function.comp_def]
    rw [hm]
    simp only [grid,score,List.map_cons,List.sum_cons,list_sum_split,Nat.cast_one]
    ring

theorem render_value {n : ℕ} (G : Graph n) (θ : Phase n) (missing : Bool) (s : ℕ)
    (l : List Cell) (r : List Output) (h : allValid l r = true) :
    evalKey (value G θ) (render missing s l r) =
      s * (l.map (score (pairGram (pairWeight G missing) θ))).sum := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => simp [render]
    | cons => simp [allValid] at h
  | cons p l ih =>
    rcases p with ⟨a,b,d⟩
    cases r with
    | nil => simp [allValid] at h
    | cons o r =>
      rw [allValid,Bool.and_eq_true] at h
      rw [render,evalKey_append,pairOut_eq G θ missing (s*d) a b o h.1,ih r h.2]
      simp only [List.map_cons,List.sum_cons,score,Nat.cast_mul]
      ring

theorem safe_render (window : Window) (missing : Bool) (s : ℕ)
    (l : List Column) (r : List Output) (h : allValid (triangle l) r = true) :
    Safe window (render missing s (triangle l) r) := by
  intro n _ G θ _ _ _
  have hk := pairGram_positive _ (pairWeight_nonneg G missing) θ
  rw [render_value G θ _ _ _ _ h,score_triangle hk]
  exact mul_nonneg (Nat.cast_nonneg s) (grid_nonneg hk l)

end KuramotoCore.Round12.Quartic.Gauge.Fast.Wide

#print axioms KuramotoCore.Round12.Quartic.Gauge.Fast.Wide.safe_render
