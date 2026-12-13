import KuramotoCore
import HessianSufficiency
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

open scoped BigOperators

namespace KuramotoCore.Canale

abbrev Fiber (k : ℕ) := Fin 2 × Fin k
abbrev Vertex (k : ℕ) := Fin 8 × Fiber k

def labels {k : ℕ} : Vertex k ≃ Fin (16*k) :=
  ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv).trans
    (finCongr (by omega))

/-- 0 means absent, 1 complete, and 2 the regular partial bipartite graph.
The diagonal is handled separately by a clique inside each fiber. -/
def edgeCode : Fin 8 → Fin 8 → ℕ :=
  ![![0,1,1,2,0,0,1,1], ![1,0,1,1,0,0,2,1],
    ![1,1,0,1,1,2,0,0], ![2,1,1,0,1,1,0,0],
    ![0,0,1,1,0,1,1,2], ![0,0,2,1,1,0,1,1],
    ![1,2,0,0,1,1,0,1], ![1,1,0,0,2,1,1,0]]

theorem edgeCode_symm (i j : Fin 8) : edgeCode i j = edgeCode j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem edgeCode_diag (i : Fin 8) : edgeCode i i = 0 := by
  fin_cases i <;> rfl

def productGraph (k : ℕ) : SimpleGraph (Vertex k) where
  Adj x y := if x.1=y.1 then x.2 ≠ y.2 else
    edgeCode x.1 y.1 = 1 ∨
      (edgeCode x.1 y.1 = 2 ∧ x.2.1=y.2.1 ∧ x.2.2≠y.2.2)
  symm := by
    intro x y h
    by_cases hi : x.1=y.1
    · rw [if_pos hi] at h
      rw [if_pos hi.symm]
      exact Ne.symm h
    · simp only [hi, Ne.symm hi, if_false] at h ⊢
      rw [edgeCode_symm y.1 x.1]
      rcases h with h | ⟨h,he,hn⟩
      · exact Or.inl h
      · exact Or.inr ⟨h,he.symm,Ne.symm hn⟩
  loopless := by intro x; simp

instance (k : ℕ) : DecidableRel (productGraph k).Adj := fun x y =>
  inferInstanceAs (Decidable (if x.1=y.1 then x.2 ≠ y.2 else
    edgeCode x.1 y.1 = 1 ∨
      (edgeCode x.1 y.1 = 2 ∧ x.2.1=y.2.1 ∧ x.2.2≠y.2.2)))

def graph (k : ℕ) : Graph (16*k) := (productGraph k).comap labels.symm

instance (k : ℕ) : DecidableRel (graph k).Adj := fun x y =>
  inferInstanceAs (Decidable ((productGraph k).Adj (labels.symm x) (labels.symm y)))

noncomputable def ratio (k : ℕ) : ℝ := ((k:ℝ)+1)/(2*(k:ℝ))
noncomputable def alpha (k : ℕ) : ℝ := Real.arctan (ratio k)

noncomputable def clusterPhase (a : ℝ) : Fin 8 → ℝ :=
  ![0,a,Real.pi/2,Real.pi/2+a,Real.pi,Real.pi+a,3*Real.pi/2,3*Real.pi/2+a]

noncomputable def phase (k : ℕ) : Phase (16*k) :=
  fun v => clusterPhase (alpha k) (labels.symm v).1

theorem ratio_pos {k : ℕ} (hk : 0 < k) : 0 < ratio k := by
  unfold ratio
  positivity

theorem ratio_le_one {k : ℕ} (hk : 0 < k) : ratio k ≤ 1 := by
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  unfold ratio
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

theorem ratio_half_lt {k : ℕ} (hk : 0 < k) : (1/2:ℝ) < ratio k := by
  unfold ratio
  apply (lt_div_iff₀ (by positivity)).mpr
  linarith

theorem cos_alpha_pos (k : ℕ) : 0 < Real.cos (alpha k) :=
  Real.cos_arctan_pos _

theorem sin_alpha_eq (k : ℕ) :
    Real.sin (alpha k) = ratio k * Real.cos (alpha k) := by
  simp only [alpha, Real.sin_arctan, Real.cos_arctan]
  ring

theorem phase_notSynchronous {k : ℕ} (hk : 0 < k) : ¬ Synchronous (phase k) := by
  intro h
  obtain ⟨z,hz⟩ := h (labels (4,0,⟨0,hk⟩)) (labels (0,0,⟨0,hk⟩))
  have hp : Real.pi = 2*Real.pi*(z:ℝ) := by simpa [phase, clusterPhase] using hz
  have hzhalf : (z:ℝ) = 1/2 := by nlinarith [Real.pi_pos]
  have hz0 : (0:ℤ) < z := by exact_mod_cast (show (0:ℝ)<z by linarith)
  have hz1 : z < (1:ℤ) := by exact_mod_cast (show (z:ℝ)<1 by linarith)
  omega

end KuramotoCore.Canale

#print axioms KuramotoCore.Canale.phase_notSynchronous
#print axioms KuramotoCore.Canale.sin_alpha_eq
