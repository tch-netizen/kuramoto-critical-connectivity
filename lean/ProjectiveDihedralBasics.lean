import ProjectiveParameterCore
import PhaseSymmetries

open scoped BigOperators Topology
open Filter

noncomputable section

namespace KuramotoCore.Round12.Projective

open QuarterCenter ProjectiveMoments

theorem energy_phase_neg {n : ℕ} (G : Graph n) (θ : Phase n) :
    energy G (fun i=>-θ i)=energy G θ := by
  classical
  unfold energy
  simp only [Real.cos_sub,Real.cos_neg,Real.sin_neg,neg_mul_neg]

theorem localMinimum_phase_neg {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) : IsLocalMinimum G (fun i=>-θ i) := by
  have hc : Continuous (fun ψ : Phase n=>fun i=>-ψ i) := by fun_prop
  have ht : Tendsto (fun ψ : Phase n=>fun i=>-ψ i) (𝓝 (fun i=>-θ i)) (𝓝 θ) := by
    simpa only [neg_neg] using hc.tendsto (fun i=>-θ i)
  have he := ht.eventually h
  change ∀ᶠ ψ in 𝓝 (fun i=>-θ i),energy G (fun i=>-θ i)≤energy G ψ
  filter_upwards [he] with ψ hψ
  simpa only [energy_phase_neg] using hψ

theorem cos_quarter_rotate (x : ℝ) (q r : Fin 4) :
    Real.cos ((x-quarterAngle q)-quarterAngle (r-q))=Real.cos (x-quarterAngle r) := by
  rw [cos_quarter_angle]
  simp_rw [cos_quarter_angle,sin_quarter_angle]
  fin_cases q <;> fin_cases r <;> norm_num [Fin.sub_def,Fin.neg_def]
  all_goals rfl

theorem sin_quarter_rotate (x : ℝ) (q r : Fin 4) :
    Real.sin ((x-quarterAngle q)-quarterAngle (r-q))=Real.sin (x-quarterAngle r) := by
  rw [sin_quarter_angle]
  simp_rw [cos_quarter_angle,sin_quarter_angle]
  fin_cases q <;> fin_cases r <;> norm_num [Fin.sub_def,Fin.neg_def]
  all_goals rfl

theorem cos_quarter_reflect (x : ℝ) (r : Fin 4) :
    Real.cos (-x-quarterAngle (-r))=Real.cos (x-quarterAngle r) := by
  simp_rw [cos_quarter_angle,Real.cos_neg,Real.sin_neg]
  fin_cases r <;> norm_num [Fin.neg_def]

theorem sin_quarter_reflect (x : ℝ) (r : Fin 4) :
    Real.sin (-x-quarterAngle (-r))=-Real.sin (x-quarterAngle r) := by
  simp_rw [sin_quarter_angle,Real.cos_neg,Real.sin_neg]
  fin_cases r <;> norm_num [Fin.neg_def]

def rotatePhase {n : ℕ} (θ : Phase n) (φ : ℝ) (q : Fin 4) : Phase n :=
  fun i=>θ i-φ-quarterAngle q

def rotateLabel {n : ℕ} (j : Fin n → Fin 4) (q : Fin 4) : Fin n → Fin 4 :=
  fun i=>j i-q

theorem localMinimum_rotatePhase {n : ℕ} (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (φ : ℝ) (q : Fin 4) : IsLocalMinimum G (rotatePhase θ φ q) := by
  have hh := (PhaseSymmetries.localMinimum_rotate_iff G θ (-φ-quarterAngle q)).mpr h
  convert hh using 1
  ext i
  dsimp [rotatePhase,PhaseSymmetries.rotate]
  ring

theorem rotate_c {n : ℕ} (θ : Phase n) (φ : ℝ) (q : Fin 4) (i : Fin n) :
    c (rotatePhase θ φ q) 0 i=c θ φ i := by
  unfold c rotatePhase
  simp only [sub_zero,cos_quarter_angle,sin_quarter_angle]
  fin_cases q <;> simp [max_comm]

theorem rotate_offset_cos {n : ℕ} (θ : Phase n) (φ : ℝ) (j : Fin n → Fin 4) (q : Fin 4) (i : Fin n) :
    Real.cos (offset (rotatePhase θ φ q) 0 (rotateLabel j q) i)=Real.cos (offset θ φ j i) := by
  simpa only [offset,rotatePhase,rotateLabel,sub_zero] using cos_quarter_rotate (θ i-φ) q (j i)

theorem rotate_coordinate {n : ℕ} (θ : Phase n) (φ : ℝ) (j : Fin n → Fin 4) (q : Fin 4) (i : Fin n) :
    coordinate (rotatePhase θ φ q) 0 (rotateLabel j q) i=coordinate θ φ j i := by
  unfold coordinate
  rw [rotate_c]
  congr 1
  simpa only [offset,rotatePhase,rotateLabel,sub_zero] using sin_quarter_rotate (θ i-φ) q (j i)

theorem reflect_c {n : ℕ} (θ : Phase n) (i : Fin n) : c (fun i=>-θ i) 0 i=c θ 0 i := by
  simp only [c,sub_zero,Real.cos_neg,Real.sin_neg,abs_neg]

theorem reflect_offset_cos {n : ℕ} (θ : Phase n) (j : Fin n → Fin 4) (i : Fin n) :
    Real.cos (offset (fun i=>-θ i) 0 (fun i=>-j i) i)=Real.cos (offset θ 0 j i) := by
  simpa only [offset,sub_zero] using cos_quarter_reflect (θ i) (j i)

theorem reflect_coordinate {n : ℕ} (θ : Phase n) (j : Fin n → Fin 4) (i : Fin n) :
    coordinate (fun i=>-θ i) 0 (fun i=>-j i) i=-coordinate θ 0 j i := by
  unfold coordinate
  rw [reflect_c]
  simp only [offset,sub_zero,sin_quarter_reflect,neg_div]

end KuramotoCore.Round12.Projective

end

#print axioms KuramotoCore.Round12.Projective.localMinimum_phase_neg
#print axioms KuramotoCore.Round12.Projective.rotate_coordinate
#print axioms KuramotoCore.Round12.Projective.reflect_coordinate
