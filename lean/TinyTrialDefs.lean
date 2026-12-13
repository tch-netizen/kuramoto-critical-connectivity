import QuarterTrial

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.TinyTrial

def edge {n : ℕ} (G : Graph n) (a b : Fin n) : ℝ := by
  classical
  exact if G.Adj a b then 1 else 0

def outside {n : ℕ} (B : Finset (Fin n)) : Finset (Fin n) := Finset.univ \ B

def group {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4) (l : Fin 4) :=
  B.filter (fun a => j a=l)

def variance {n : ℕ} (B : Finset (Fin n)) (t : Phase n) : ℝ := ∑ a ∈ B, (t a)^2

def mainRe {n : ℕ} (j : Fin n → Fin 4) (t : Phase n) (a : Fin n) : ℝ :=
  QuarterTrial.trialRe (j a) (t a) 1

def mainIm {n : ℕ} (j : Fin n → Fin 4) (t : Phase n) (a : Fin n) : ℝ :=
  QuarterTrial.trialIm (j a) (t a) 1

def realDirection {n : ℕ} (θ : Phase n) (α : ℝ) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (t : Phase n) : Phase n := by
  classical
  exact fun a => if a∈B then mainRe j t a else Real.cos (θ a-α)

def imagDirection {n : ℕ} (θ : Phase n) (α : ℝ) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (t : Phase n) : Phase n := by
  classical
  exact fun a => if a∈B then mainIm j t a else Real.sin (θ a-α)

/-- Ordered main-main contribution. -/
def mainForm {n : ℕ} (G : Graph n) (θ : Phase n) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (t : Phase n) : ℝ :=
  ∑ a ∈ B, ∑ b ∈ B, edge G a b*Real.cos (θ a-θ b)*
    QuarterTrial.pairSquare (j a) (j b) (t a) (t b) 1

/-- Both orientations of the main-stray contribution. -/
def crossForm {n : ℕ} (G : Graph n) (θ : Phase n) (α : ℝ) (B : Finset (Fin n))
    (j : Fin n → Fin 4) (t : Phase n) : ℝ :=
  2*∑ e ∈ outside B, ∑ a ∈ B, edge G e a*Real.cos (θ e-θ a)*
    ((Real.cos (θ e-α)-mainRe j t a)^2+(Real.sin (θ e-α)-mainIm j t a)^2)

/-- The main multiplier's boundary term has the sign used in the trial estimate. -/
def boundary {n : ℕ} (G : Graph n) (θ : Phase n) (B : Finset (Fin n))
    (t : Phase n) : ℝ :=
  4*∑ a ∈ B, ∑ e ∈ outside B, edge G a e*QuarterTrial.multiplier (t a)*Real.sin (θ a-θ e)

/-- Ordered stray-stray contribution. -/
def strayForm {n : ℕ} (G : Graph n) (θ : Phase n) (α : ℝ) (B : Finset (Fin n)) : ℝ :=
  ∑ e ∈ outside B, ∑ f ∈ outside B, edge G e f*Real.cos (θ e-θ f)*
    ((Real.cos (θ e-α)-Real.cos (θ f-α))^2+
      (Real.sin (θ e-α)-Real.sin (θ f-α))^2)

def strayAngularEnergy {n : ℕ} (θ : Phase n) (α : ℝ) (B : Finset (Fin n)) : ℝ :=
  ∑ e ∈ outside B, min (Real.cos (θ e-α)^2) (Real.sin (θ e-α)^2)

theorem edge_nonneg {n : ℕ} (G : Graph n) (a b : Fin n) : 0 ≤ edge G a b := by
  classical
  unfold edge
  split_ifs <;> norm_num

theorem edge_le_one {n : ℕ} (G : Graph n) (a b : Fin n) : edge G a b ≤ 1 := by
  classical
  unfold edge
  split_ifs <;> norm_num

theorem edge_symm {n : ℕ} (G : Graph n) (a b : Fin n) : edge G a b=edge G b a := by
  classical
  simp only [edge,G.adj_comm]

end KuramotoCore.Round12.TinyTrial

end

#print axioms KuramotoCore.Round12.TinyTrial.edge_symm
