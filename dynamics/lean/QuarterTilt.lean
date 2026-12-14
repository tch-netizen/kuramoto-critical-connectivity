import QuarterEnergy
import Mathlib.Tactic.LinearCombination

/-!
A two-test proof of the directional sign condition. The varying part
is affine in r after summing over edges. This bypasses any need to
construct the connected components of individual corners.
-/
noncomputable section
open Real Finset
namespace Dynamics.Quarter
variable {n : ℕ}

def tx (θ e : Phase n) (r : ℝ) : Phase n :=
  fun i => r * cos (θ i) - e i * sin (θ i)
def ty (θ e : Phase n) (r : ℝ) : Phase n :=
  fun i => r * sin (θ i) + e i * cos (θ i)

theorem tilt_kernel {G : Graph n} {θ e : Phase n} (sq : Square θ)
    (pos : ∀ v, 0 ≤ second G θ v) (he : second G θ e = 0) (r : ℝ) :
    second G θ (tx θ e r) = 0 ∧ second G θ (ty θ e r) = 0 := by
  have hh (p) (hp : p ∈ edges G) :
      cos (d θ p) * (d (tx θ e r) p)^2 = 0 ∧
      cos (d θ p) * (d (ty θ e r) p)^2 = 0 := by
    rcases edge_cos sq pos hp with h|h
    · have hc := chord θ p
      rw [h] at hc
      have hx : d (X θ) p = 0 := by nlinarith [sq_nonneg (d (Y θ) p)]
      have hy : d (Y θ) p = 0 := by nlinarith [sq_nonneg (d (X θ) p)]
      have hz := kernel_edge sq pos he hp h
      have hx' : cos (θ p.1) = cos (θ p.2) := sub_eq_zero.mp hx
      have hy' : sin (θ p.1) = sin (θ p.2) := sub_eq_zero.mp hy
      have hz' : e p.1 = e p.2 := sub_eq_zero.mp hz
      simp [d, tx, ty, hx', hy', hz']
    · simp [h]
  exact ⟨sum_eq_zero (fun p hp => (hh p hp).1), sum_eq_zero (fun p hp => (hh p hp).2)⟩

theorem tilt_edge (θ e : Phase n) (r : ℝ) (p : Pair n) :
    (d (tx θ e r) p)^2 + (d (ty θ e r) p)^2 =
      r^2 * (2 * (1 - cos (d θ p))) + 2*r*d e p*sin (d θ p) +
      ((d (tx θ e 0) p)^2 + (d (ty θ e 0) p)^2) := by
  rw [← chord, show sin (d θ p) = sin (θ p.1)*cos (θ p.2) - cos (θ p.1)*sin (θ p.2)
    from sin_sub _ _]
  unfold d tx ty X Y
  ring

theorem tilt_sum {G : Graph n} {θ e : Phase n} (sq : Square θ)
    (pos : ∀ v, 0 ≤ second G θ v) (he : second G θ e = 0)
    (r : ℝ) :
    third G θ e (tx θ e r) + third G θ e (ty θ e r) =
      (-2*r^2) * first G θ e + (-2*r) * (∑ p ∈ edges G, (d e p)^2) +
      (third G θ e (tx θ e 0) + third G θ e (ty θ e 0)) := by
  unfold third first
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  rw [← mul_add, tilt_edge]
  rcases edge_cos sq pos hp with h|h
  · simp [kernel_edge sq pos he hp h]
  · rw [h]
    have ht := sin_sq_add_cos_sq (d θ p)
    rw [h] at ht
    have hu : sin (d θ p)^2 = 1 := by linarith
    linear_combination -2 * r * (d e p)^2 * hu

def centre (v : Phase n) : Phase n := fun i => v i - ((∑ j, v j) / (n:ℝ))

theorem centre_sum (v : Phase n) (hn : 0 < n) : ∑ i, centre v i = 0 := by
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [centre, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

@[simp] theorem d_centre (v : Phase n) (p : Pair n) : d (centre v) p = d v p := by
  unfold centre d
  ring

/-- Strict sign along some other Hessian-kernel direction, with global rotation removed. -/
theorem negative_in_kernel {G : Graph n} {θ e : Phase n} (hc : G.Connected)
    (sq : Square θ) (stat : ∀ v, first G θ v = 0)
    (pos : ∀ v, 0 ≤ second G θ v) (he : second G θ e = 0)
    (hnc : ∃ i j, e i ≠ e j) :
    ∃ h : Phase n, ∑ i, h i = 0 ∧ second G θ h = 0 ∧ third G θ e h < 0 := by
  let S := ∑ p ∈ edges G, (d e p)^2
  let C := third G θ e (tx θ e 0) + third G θ e (ty θ e 0)
  let r := (C + 1)/(2*S)
  have hp : 0 < S := edge_norm_pos hc hnc
  have ha : -2*r*S + C = -1 := by
    unfold r
    field_simp
    ring
  have ht : third G θ e (tx θ e r) + third G θ e (ty θ e r) < 0 := by
    rw [tilt_sum sq pos he r, stat, mul_zero, zero_add]
    change -2*r*S + C < 0
    rw [ha]
    norm_num
  obtain ⟨hx, hy⟩ := tilt_kernel sq pos he r
  have hex : ∃ v, second G θ v = 0 ∧ third G θ e v < 0 := by
    rcases lt_or_ge (third G θ e (tx θ e r)) 0 with h|h
    · exact ⟨_, hx, h⟩
    · exact ⟨_, hy, by linarith only [ht,h]⟩
  obtain ⟨v,hv,hneg⟩ := hex
  obtain ⟨i,_,_⟩ := hnc
  exact ⟨centre v, centre_sum v (Nat.zero_lt_of_lt i.isLt),
    by simpa only [second,d_centre] using hv,
    by simpa only [third,d_centre] using hneg⟩

#print axioms negative_in_kernel

end Dynamics.Quarter
