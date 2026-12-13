import Mathlib

namespace KuramotoCore.S7Template

open Finset

/-- A cluster template with `m` clusters and rational data.
  `x a` : relative size of cluster a
  `P a b` : link density between clusters a and b
  `(u a, v a)` : unit vector (cos φ_a, sin φ_a), the phase of cluster a -/
structure Template (m : ℕ) where
  x : Fin m → ℚ
  P : Fin m → Fin m → ℚ
  u : Fin m → ℚ
  v : Fin m → ℚ

variable {m : ℕ}

/-- cos (φ_a - φ_b) -/
def Template.cosd (T : Template m) (a b : Fin m) : ℚ :=
  T.u a * T.u b + T.v a * T.v b

/-- sin (φ_a - φ_b) -/
def Template.sind (T : Template m) (a b : Fin m) : ℚ :=
  T.v a * T.u b - T.u a * T.v b

/-- normalized degree of cluster a -/
def Template.deg (T : Template m) (a : Fin m) : ℚ :=
  ∑ b : Fin m, T.P a b * T.x b

/-- strict template (O'Keeffe, arXiv:2610.21271, Sec. III), with the realization
    hypotheses of Lemma 2 (rational data, diagonal densities < 1) built in -/
def Template.IsStrict (T : Template m) : Prop :=
  (∀ a, 0 < T.x a) ∧
  (∑ a : Fin m, T.x a) = 1 ∧
  (∀ a b, T.P a b = T.P b a) ∧
  (∀ a b, 0 ≤ T.P a b ∧ T.P a b ≤ 1) ∧
  (∀ a, T.P a a < 1) ∧
  (∀ a, T.u a ^ 2 + T.v a ^ 2 = 1) ∧
  (∃ a b, T.u a ≠ T.u b ∨ T.v a ≠ T.v b) ∧
  (∀ a, ∑ b : Fin m, T.P a b * T.x b * T.sind a b = 0) ∧
  (∀ a, 0 < ∑ b : Fin m, T.P a b * T.x b * T.cosd a b) ∧
  (∀ y : Fin m → ℝ, (∃ a b, y a ≠ y b) →
     0 < ∑ a : Fin m, ∑ b : Fin m,
       ((T.x a * T.x b * T.P a b * T.cosd a b : ℚ) : ℝ) * (y a - y b) ^ 2)

end KuramotoCore.S7Template
