import ProjectiveCoordinates
import TinyTrialDecomposition

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.Projective

open QuarterCenter QuarterTrial

def trialRe (j : Fin 4) (a : ℝ) : ℝ := cornerRe j - cornerIm j * a
def trialIm (j : Fin 4) (a : ℝ) : ℝ := cornerIm j + cornerRe j * a
def pairSquare (j l : Fin 4) (a b : ℝ) : ℝ :=
  (trialRe j a - trialRe l b)^2 + (trialIm j a - trialIm l b)^2
def multiplier (k a : ℝ) : ℝ := 2*a + k*a^3
def pairCos (j l : Fin 4) (a b : ℝ) : ℝ :=
  trialRe j a * trialRe l b + trialIm j a * trialIm l b
def pairSin (j l : Fin 4) (a b : ℝ) : ℝ :=
  trialIm j a * trialRe l b - trialRe j a * trialIm l b
def numerator (j l : Fin 4) (k a b : ℝ) : ℝ :=
  pairCos j l a b * pairSquare j l a b +
    (multiplier k a - multiplier k b) * pairSin j l a b

theorem same_numerator (j : Fin 4) (k a b : ℝ) :
    numerator j j k a b = (3+a*b+k*(a^2+a*b+b^2))*(a-b)^2 := by
  fin_cases j <;>
    norm_num [numerator,pairCos,pairSin,pairSquare,trialRe,trialIm,
      multiplier,cornerRe,cornerIm] <;> ring

theorem adjacent_numerator (j : Fin 4) (k a b : ℝ) :
    numerator j (j+1) k a b = -2*(a-b)^2+(a-b)^3-
      k*(a^3-b^3)*(1+a*b) := by
  fin_cases j <;>
    norm_num [numerator,pairCos,pairSin,pairSquare,trialRe,trialIm,
      multiplier,cornerRe,cornerIm,Fin.add_def] <;> ring

theorem opposite_numerator (j : Fin 4) (k a b : ℝ) :
    numerator j (j+2) k a b =
      -((1+a*b)*(4+(a+b)^2)+2*(a-b)^2+k*(a^3-b^3)*(a-b)) := by
  fin_cases j <;>
    norm_num [numerator,pairCos,pairSin,pairSquare,trialRe,trialIm,
      multiplier,cornerRe,cornerIm,Fin.add_def] <;> ring

theorem numerator_symm (j l : Fin 4) (k a b : ℝ) :
    numerator j l k a b = numerator l j k b a := by
  unfold numerator pairCos pairSin pairSquare
  ring

theorem actual_pair_cos {n : ℕ} (θ : Phase n) (φ : ℝ) (j : Fin n → Fin 4)
    (hselected : ∀ i, Real.cos (offset θ φ j i) = c θ φ i) (i l : Fin n) :
    Real.cos (θ i-θ l) = c θ φ i * c θ φ l *
      pairCos (j i) (j l) (coordinate θ φ j i) (coordinate θ φ j l) := by
  rw [show θ i-θ l=(θ i-φ)-(θ l-φ) by ring, Real.cos_sub,
    selected_phase_cos θ φ j hselected i, selected_phase_cos θ φ j hselected l,
    selected_phase_sin θ φ j hselected i, selected_phase_sin θ φ j hselected l]
  unfold pairCos trialRe trialIm
  ring

theorem actual_pair_sin {n : ℕ} (θ : Phase n) (φ : ℝ) (j : Fin n → Fin 4)
    (hselected : ∀ i, Real.cos (offset θ φ j i) = c θ φ i) (i l : Fin n) :
    Real.sin (θ i-θ l) = c θ φ i * c θ φ l *
      pairSin (j i) (j l) (coordinate θ φ j i) (coordinate θ φ j l) := by
  rw [show θ i-θ l=(θ i-φ)-(θ l-φ) by ring, Real.sin_sub,
    selected_phase_cos θ φ j hselected i, selected_phase_cos θ φ j hselected l,
    selected_phase_sin θ φ j hselected i, selected_phase_sin θ φ j hselected l]
  unfold pairSin trialRe trialIm
  ring

theorem actual_adjusted_pair {n : ℕ} (θ : Phase n) (φ : ℝ) (j : Fin n → Fin 4)
    (hselected : ∀ i, Real.cos (offset θ φ j i) = c θ φ i) (k : ℝ) (i l : Fin n) :
    Real.cos (θ i-θ l)*pairSquare (j i) (j l) (coordinate θ φ j i) (coordinate θ φ j l) +
      (multiplier k (coordinate θ φ j i)-multiplier k (coordinate θ φ j l))*
        Real.sin (θ i-θ l) =
      c θ φ i*c θ φ l*numerator (j i) (j l) k (coordinate θ φ j i) (coordinate θ φ j l) := by
  rw [actual_pair_cos θ φ j hselected, actual_pair_sin θ φ j hselected]
  unfold numerator
  ring

def form {n : ℕ} (G : Graph n) (θ : Phase n) (j : Fin n → Fin 4) (a : Phase n) : ℝ :=
  hessianForm G θ (fun i => trialRe (j i) (a i)) +
    hessianForm G θ (fun i => trialIm (j i) (a i))

theorem localMinimum_form_nonneg {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (j : Fin n → Fin 4) (a : Phase n) :
    0 ≤ form G θ j a :=
  add_nonneg (localMinimum_hessian_nonneg G h _) (localMinimum_hessian_nonneg G h _)

theorem ordered_trial_eq {n : ℕ} (G : Graph n) (θ : Phase n)
    (j : Fin n → Fin 4) (a : Phase n) :
    (∑ i, ∑ l, TinyTrial.edge G i l * Real.cos (θ i-θ l) *
      pairSquare (j i) (j l) (a i) (a l)) = 2*form G θ j a := by
  simp only [pairSquare, mul_add, Finset.sum_add_distrib,
    TinyTrial.ordered_hessian_eq, form]

theorem localMinimum_ordered_cancellation {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (v : Phase n) :
    (∑ i, ∑ l, TinyTrial.edge G i l*(v i-v l)*Real.sin (θ i-θ l)) = 0 := by
  classical
  have hs (i l : Fin n) : Real.sin (θ l-θ i) = -Real.sin (θ i-θ l) := by
    rw [show θ l-θ i=-(θ i-θ l) by ring, Real.sin_neg]
  have he := HessianSufficiency.edge_sum_eq_half G
    (fun i l => Real.sin (θ i-θ l)*(v i-v l)) (fun i l => by dsimp only; rw [hs]; ring)
  have hz := HessianSufficiency.linearForm_eq_zero G θ v
    (fun i => (localMinimum_vertex_conditions G h i).1)
  have hleft : (∑ i, ∑ l, if i<l ∧ G.Adj i l then
      Real.sin (θ i-θ l)*(v i-v l) else 0) = 0 := by
    simpa only [HessianSufficiency.linearForm, ite_mul, zero_mul] using hz
  rw [hleft] at he
  have hright : (∑ i, ∑ l, if G.Adj i l then Real.sin (θ i-θ l)*(v i-v l) else 0) =
      (∑ i, ∑ l, TinyTrial.edge G i l*(v i-v l)*Real.sin (θ i-θ l)) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro l hl
    unfold TinyTrial.edge
    split_ifs <;> ring
  rw [hright] at he
  linarith only [he]

/-- The adjusted projective kernels are exactly two physical Hessian forms;
stationarity cancels the added multiplier for every real parameter. -/
theorem localMinimum_numerator_sum_eq {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (φ : ℝ) (j : Fin n → Fin 4)
    (hselected : ∀ i, Real.cos (offset θ φ j i) = c θ φ i) (k : ℝ) :
    (∑ i, ∑ l, TinyTrial.edge G i l * c θ φ i * c θ φ l *
      numerator (j i) (j l) k (coordinate θ φ j i) (coordinate θ φ j l)) =
      2*form G θ j (coordinate θ φ j) := by
  have hterm (i l : Fin n) : TinyTrial.edge G i l*c θ φ i*c θ φ l*
      numerator (j i) (j l) k (coordinate θ φ j i) (coordinate θ φ j l) =
      TinyTrial.edge G i l*Real.cos (θ i-θ l)*
        pairSquare (j i) (j l) (coordinate θ φ j i) (coordinate θ φ j l) +
      TinyTrial.edge G i l*(multiplier k (coordinate θ φ j i)-
        multiplier k (coordinate θ φ j l))*Real.sin (θ i-θ l) := by
    have hh := actual_adjusted_pair θ φ j hselected k i l
    calc
      _ = TinyTrial.edge G i l*(c θ φ i*c θ φ l*
          numerator (j i) (j l) k (coordinate θ φ j i) (coordinate θ φ j l)) := by ring
      _ = _ := by rw [← hh]; ring
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [ordered_trial_eq, localMinimum_ordered_cancellation G h]
  ring

end KuramotoCore.Round12.Projective

end

#print axioms KuramotoCore.Round12.Projective.actual_adjusted_pair
#print axioms KuramotoCore.Round12.Projective.localMinimum_numerator_sum_eq
