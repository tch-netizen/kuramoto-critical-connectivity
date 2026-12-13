import TrialRemainders

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.QuarterTrial

def correction (k : ℝ) : ℝ := -1-k^2/2

def cornerRe (j : Fin 4) : ℝ := if j.val=0 then 1 else if j.val=2 then -1 else 0
def cornerIm (j : Fin 4) : ℝ := if j.val=1 then 1 else if j.val=3 then -1 else 0

private theorem cornerRe_step (j : Fin 4) : cornerRe (j+1) = -cornerIm j := by
  fin_cases j <;> norm_num [cornerRe, cornerIm, Fin.add_def]

private theorem cornerIm_step (j : Fin 4) : cornerIm (j+1) = cornerRe j := by
  fin_cases j <;> norm_num [cornerRe, cornerIm, Fin.add_def]

private theorem cornerRe_opposite (j : Fin 4) : cornerRe (j+2) = -cornerRe j := by
  fin_cases j <;> norm_num [cornerRe, cornerIm, Fin.add_def]

private theorem cornerIm_opposite (j : Fin 4) : cornerIm (j+2) = -cornerIm j := by
  fin_cases j <;> norm_num [cornerRe, cornerIm, Fin.add_def]

/-- Real and imaginary parts of i^j (1+ell*t^2+i*k*t). -/
def trialRe (j : Fin 4) (t k : ℝ) : ℝ :=
  cornerRe j*(1+correction k*t^2)-cornerIm j*k*t

def trialIm (j : Fin 4) (t k : ℝ) : ℝ :=
  cornerIm j*(1+correction k*t^2)+cornerRe j*k*t

def pairSquare (j l : Fin 4) (x y k : ℝ) : ℝ :=
  (trialRe j x k-trialRe l y k)^2+(trialIm j x k-trialIm l y k)^2

def multiplier (t : ℝ) : ℝ := t-2*t^3/3

theorem trial_norm_square (j : Fin 4) (t k : ℝ) :
    (trialRe j t k)^2+(trialIm j t k)^2 =
      1-2*t^2+(correction k)^2*t^4 := by
  fin_cases j <;> norm_num [trialRe,trialIm,cornerRe,cornerIm,correction] <;> ring

theorem adjacent_pairSquare (j : Fin 4) (x y k : ℝ) :
    pairSquare j (j+1) x y k =
      2-2*(x^2+y^2)-2*k*(x-y)+(correction k)^2*(x^4+y^4)+
        2*correction k*k*x*y*(x-y) := by
  simp only [pairSquare,trialRe,trialIm,cornerRe_step,cornerIm_step]
  fin_cases j <;> norm_num [cornerRe,cornerIm,correction] <;> ring

theorem same_pairSquare (j : Fin 4) (x y k : ℝ) :
    pairSquare j j x y k = k^2*(x-y)^2+(correction k)^2*(x^2-y^2)^2 := by
  fin_cases j <;> norm_num [pairSquare,trialRe,trialIm,cornerRe,cornerIm,correction] <;> ring

theorem opposite_pairSquare (j : Fin 4) (x y k : ℝ) :
    pairSquare j (j+2) x y k =
      (2+correction k*(x^2+y^2))^2+k^2*(x+y)^2 := by
  simp only [pairSquare,trialRe,trialIm,cornerRe_opposite,cornerIm_opposite]
  fin_cases j <;> norm_num [cornerRe,cornerIm,correction] <;> ring

theorem multiplier_difference (x y : ℝ) :
    multiplier x-multiplier y = (x-y)*(1-2*(x^2+x*y+y^2)/3) := by
  unfold multiplier
  ring

/-- The trial uses two real physical Hessian directions. No new stability
definition or complex positivity assumption is introduced. -/
noncomputable def form {n : ℕ} (G : Graph n) (θ : Phase n)
    (j : Fin n → Fin 4) (t : Phase n) (k : ℝ) : ℝ :=
  hessianForm G θ (fun a => trialRe (j a) (t a) k)+
    hessianForm G θ (fun a => trialIm (j a) (t a) k)

theorem localMinimum_form_nonneg {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (j : Fin n → Fin 4) (t : Phase n) (k : ℝ) :
    0 ≤ form G θ j t k := by
  exact add_nonneg (localMinimum_hessian_nonneg G h _)
    (localMinimum_hessian_nonneg G h _)

/-- Exact edge-once interpretation, preserving the frozen graph normalization. -/
theorem form_eq_edge_sum {n : ℕ} (G : Graph n) [DecidableRel G.Adj] (θ : Phase n)
    (j : Fin n → Fin 4) (t : Phase n) (k : ℝ) :
    form G θ j t k = ∑ a : Fin n, ∑ b : Fin n,
      if a < b ∧ G.Adj a b then
        Real.cos (θ a-θ b)*pairSquare (j a) (j b) (t a) (t b) k else 0 := by
  classical
  unfold form hessianForm pairSquare
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b hb
  split_ifs <;> ring

/-- The cubic multiplier cancels exactly at every physical local minimum.
Grouping this identity by quarter labels is the next main-cluster proof step. -/
theorem localMinimum_multiplier_cancellation {n : ℕ} (G : Graph n)
    [DecidableRel G.Adj] {θ : Phase n} (h : IsLocalMinimum G θ) (t : Phase n) :
    (∑ a : Fin n, ∑ b : Fin n, if a < b ∧ G.Adj a b then
      Real.sin (θ a-θ b)*(multiplier (t a)-multiplier (t b)) else 0) = 0 := by
  classical
  have he := HessianSufficiency.linearForm_eq_zero G θ (fun a => multiplier (t a))
    (fun a => (localMinimum_vertex_conditions G h a).1)
  simpa only [HessianSufficiency.linearForm, ite_mul, zero_mul] using he

end KuramotoCore.Round12.QuarterTrial

end

#print axioms KuramotoCore.Round12.QuarterTrial.adjacent_pairSquare
#print axioms KuramotoCore.Round12.QuarterTrial.localMinimum_form_nonneg
#print axioms KuramotoCore.Round12.QuarterTrial.form_eq_edge_sum
#print axioms KuramotoCore.Round12.QuarterTrial.localMinimum_multiplier_cancellation
