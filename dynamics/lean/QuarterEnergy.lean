import Mathlib.Combinatorics.SimpleGraph.Path
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
On an arbitrary connected graph the two uncontracted coordinate tests
(cos θ, sin θ) suffice, even for arbitrarily disconnected corner classes.
No critical-density result is imported. Edges are counted once.
-/
noncomputable section
open Finset Real
namespace Dynamics.Quarter

variable {n : ℕ}

abbrev Phase (n : ℕ) := Fin n → ℝ
abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
abbrev Pair (n : ℕ) := Fin n × Fin n

def edges (G : Graph n) : Finset (Pair n) := by
  classical
  exact univ.filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2

@[simp] theorem mem_edges (G : Graph n) (p : Pair n) :
    p ∈ edges G ↔ p.1 < p.2 ∧ G.Adj p.1 p.2 := by
  classical
  simp [edges]

def d (v : Phase n) (p : Pair n) := v p.1 - v p.2
def energy (G : Graph n) (θ : Phase n) :=
  ∑ p ∈ edges G, (1 - cos (d θ p))
def first (G : Graph n) (θ v : Phase n) :=
  ∑ p ∈ edges G, sin (d θ p) * d v p
def second (G : Graph n) (θ v : Phase n) :=
  ∑ p ∈ edges G, cos (d θ p) * (d v p)^2
def third (G : Graph n) (θ e v : Phase n) :=
  ∑ p ∈ edges G, -sin (d θ p) * d e p * (d v p)^2

/-- All pair differences are integer multiples of a quarter turn. -/
def Square (θ : Phase n) : Prop :=
  ∀ i j, cos (θ i - θ j) = 1 ∨ cos (θ i - θ j) = 0 ∨ cos (θ i - θ j) = -1

def X (θ : Phase n) : Phase n := fun i => cos (θ i)
def Y (θ : Phase n) : Phase n := fun i => sin (θ i)

theorem chord (θ : Phase n) (p : Pair n) :
    d (X θ) p ^ 2 + d (Y θ) p ^ 2 = 2 * (1 - cos (d θ p)) := by
  unfold d X Y
  rw [Real.cos_sub]
  linarith only [sin_sq_add_cos_sq (θ p.1), sin_sq_add_cos_sq (θ p.2)]

/-- The PSD Hessian and the square constraint exclude every opposite edge. -/
theorem edge_cos {G : Graph n} {θ : Phase n} (sq : Square θ)
    (pos : ∀ v, 0 ≤ second G θ v) {p : Pair n} (hp : p ∈ edges G) :
    cos (d θ p) = 1 ∨ cos (d θ p) = 0 := by
  let f (a : Pair n) := cos (d θ a) * (d (X θ) a)^2 + cos (d θ a) * (d (Y θ) a)^2
  have fe (a : Pair n) : f a = cos (d θ a) * (2 * (1 - cos (d θ a))) := by
    unfold f
    rw [← mul_add, chord]
  have hf (a : Pair n) (_ : a ∈ edges G) : f a ≤ 0 := by
    rw [fe]
    have hs : cos (d θ a) = 1 ∨ cos (d θ a) = 0 ∨ cos (d θ a) = -1 := sq _ _
    rcases hs with h|h|h <;> rw [h] <;> norm_num
  have hz : ∑ a ∈ edges G, f a = 0 := by
    refine le_antisymm (sum_nonpos hf) ?_
    unfold f
    rw [sum_add_distrib]
    exact add_nonneg (pos _) (pos _)
  have he := (sum_eq_zero_iff_of_nonpos hf).mp hz p hp
  rw [fe] at he
  have hs : cos (d θ p) = 1 ∨ cos (d θ p) = 0 ∨ cos (d θ p) = -1 := sq _ _
  rcases hs with h|h|h
  · exact Or.inl h
  · exact Or.inr h
  · rw [h] at he
    norm_num at he

theorem kernel_edge {G : Graph n} {θ e : Phase n} (sq : Square θ)
    (pos : ∀ v, 0 ≤ second G θ v) (he : second G θ e = 0)
    {p : Pair n} (hp : p ∈ edges G) (h : cos (d θ p) = 1) : d e p = 0 := by
  have nn (a : Pair n) (ha : a ∈ edges G) : 0 ≤ cos (d θ a) * (d e a)^2 := by
    rcases edge_cos sq pos ha with hc|hc <;> rw [hc] <;> simp [sq_nonneg]
  have hu := (sum_eq_zero_iff_of_nonneg nn).mp he p hp
  rw [h, one_mul] at hu
  exact sq_eq_zero_iff.mp hu

theorem edge_norm_pos {G : Graph n} (hc : G.Connected) {e : Phase n}
    (hnc : ∃ i j, e i ≠ e j) : 0 < ∑ p ∈ edges G, (d e p)^2 := by
  have hn (p : Pair n) (_ : p ∈ edges G) : 0 ≤ (d e p)^2 := sq_nonneg _
  refine lt_of_le_of_ne (sum_nonneg hn) ?_
  intro hz
  have h (i j) (ha : G.Adj i j) : e i = e j := by
    rcases lt_trichotomy i j with hl|hl|hl
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg hn).mp hz.symm
        (i,j) ((mem_edges _ _).mpr ⟨hl,ha⟩)))
    · rw [hl]
    · exact (sub_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg hn).mp hz.symm
        (j,i) ((mem_edges _ _).mpr ⟨hl,ha.symm⟩)))).symm
  obtain ⟨i,j,hne⟩ := hnc
  apply hne
  obtain ⟨w⟩ := hc i j
  clear hne
  induction w with
  | nil => rfl
  | cons ha _ ih => exact (h _ _ ha).trans ih

end Dynamics.Quarter
