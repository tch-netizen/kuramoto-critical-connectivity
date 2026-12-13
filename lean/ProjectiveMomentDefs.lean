import ProjectiveRadicals
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.ProjectiveMoments

def moment {n : ℕ} (S : Finset (Fin n)) (w a : Phase n) (k : ℕ) : ℝ :=
  ∑ i ∈ S, w i * a i ^ k

def rawSecond {n : ℕ} (S : Finset (Fin n)) (a : Phase n) : ℝ :=
  ∑ i ∈ S, (a i)^2

def loss {n : ℕ} (S : Finset (Fin n)) (w a : Phase n) : ℝ :=
  (S.card : ℝ) - moment S w a 0

def gram {n k : ℕ} (S : Finset (Fin n)) (w : Phase n)
    (f : Fin n → Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun p q => ∑ i ∈ S, w i * f i p * f i q

theorem gram_posSemidef {n k : ℕ} (S : Finset (Fin n)) (w : Phase n)
    (f : Fin n → Fin k → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) :
    (gram S w f).PosSemidef := by
  classical
  let A : Matrix (Fin n) (Fin k) ℝ := fun i p =>
    if i ∈ S then Real.sqrt (w i) * f i p else 0
  have heq : A.conjTranspose * A = gram S w f := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
    change (∑ i, A i p * A i q) = ∑ i ∈ S, w i * f i p * f i q
    calc
      _ = ∑ i, if i ∈ S then w i*f i p*f i q else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        by_cases hs : i ∈ S
        · simp only [A, if_pos hs]
          calc
            _ = (Real.sqrt (w i))^2 * f i p * f i q := by ring
            _ = _ := by rw [Real.sq_sqrt (hw i hs)]
        · simp [A, hs]
      _ = _ := by simp
  rw [← heq]
  exact Matrix.posSemidef_conjTranspose_mul_self A

def hankel {n : ℕ} (S : Finset (Fin n)) (w a : Phase n) (k : ℕ) :
    Matrix (Fin k) (Fin k) ℝ := fun p q => moment S w a (p.val+q.val)

theorem hankel_posSemidef {n : ℕ} (S : Finset (Fin n)) (w a : Phase n)
    (k : ℕ) (hw : ∀ i ∈ S, 0 ≤ w i) :
    (hankel S w a k).PosSemidef := by
  have h := gram_posSemidef S w (fun i (p : Fin k) => a i^p.val) hw
  convert h using 1
  ext p q
  simp [hankel, gram, moment, pow_add, mul_assoc]

theorem weighted_cauchy {n : ℕ} (S : Finset (Fin n)) (w f g : Phase n)
    (hw : ∀ i ∈ S, 0 ≤ w i) :
    (∑ i ∈ S, w i*f i*g i)^2 ≤
      (∑ i ∈ S, w i*(f i)^2) * (∑ i ∈ S, w i*(g i)^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun i => Real.sqrt (w i)*f i) (fun i => Real.sqrt (w i)*g i)
  have hid (i : Fin n) (hi : i ∈ S) :
      (Real.sqrt (w i)*f i)*(Real.sqrt (w i)*g i) = w i*f i*g i := by
    calc
      _ = (Real.sqrt (w i))^2*f i*g i := by ring
      _ = _ := by rw [Real.sq_sqrt (hw i hi)]
  have hsq (v : Phase n) (i : Fin n) (hi : i ∈ S) :
      (Real.sqrt (w i)*v i)^2 = w i*(v i)^2 := by
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  simpa only [Finset.sum_congr rfl hid,
    Finset.sum_congr rfl (hsq f), Finset.sum_congr rfl (hsq g)] using h

def localizerWeight {n : ℕ} (w a : Phase n) : Phase n :=
  fun i => w i * (1-(a i)^2)

theorem localizerWeight_nonneg {n : ℕ} (S : Finset (Fin n)) (w a : Phase n)
    (hw : ∀ i ∈ S, 0 ≤ w i) (ha : ∀ i ∈ S, |a i| ≤ 1) :
    ∀ i ∈ S, 0 ≤ localizerWeight w a i := by
  intro i hi
  exact mul_nonneg (hw i hi) (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr (ha i hi)))

theorem localizer_moment {n : ℕ} (S : Finset (Fin n)) (w a : Phase n) (k : ℕ) :
    moment S (localizerWeight w a) a k = moment S w a k - moment S w a (k+2) := by
  unfold moment localizerWeight
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [pow_add]
  ring

theorem localizer_posSemidef {n : ℕ} (S : Finset (Fin n)) (w a : Phase n)
    (k : ℕ) (hw : ∀ i ∈ S, 0 ≤ w i) (ha : ∀ i ∈ S, |a i| ≤ 1) :
    (hankel S (localizerWeight w a) a k).PosSemidef :=
  hankel_posSemidef S _ a k (localizerWeight_nonneg S w a hw ha)

end KuramotoCore.Round12.ProjectiveMoments

end

#print axioms KuramotoCore.Round12.ProjectiveMoments.gram_posSemidef
#print axioms KuramotoCore.Round12.ProjectiveMoments.weighted_cauchy
#print axioms KuramotoCore.Round12.ProjectiveMoments.localizer_posSemidef
