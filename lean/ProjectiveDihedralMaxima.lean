import ProjectiveDihedralMoments

open scoped BigOperators

namespace KuramotoCore.Round12.Projective

open QuarterCenter

theorem rotate_c_at {n : ℕ} (θ : Phase n) (φ σ : ℝ) (q : Fin 4) (i : Fin n) :
    c (rotatePhase θ φ q) σ i=c θ (σ+φ+quarterAngle q) i := by
  unfold c rotatePhase
  congr 3 <;> ring

theorem reflect_c_at {n : ℕ} (θ : Phase n) (σ : ℝ) (i : Fin n) :
    c (fun i=>-θ i) σ i=c θ (-σ) i := by
  unfold c
  have he : -θ i-σ=-(θ i-(-σ)) := by ring
  rw [he,Real.cos_neg,Real.sin_neg,abs_neg]

theorem rotate_maximizer {n : ℕ} (θ : Phase n) (φ : ℝ) (q : Fin 4)
    (hmax : ∀ σ,Y θ σ≤Y θ φ) : ∀ σ,Y (rotatePhase θ φ q) σ≤Y (rotatePhase θ φ q) 0 := by
  intro σ
  have hh := hmax (σ+φ+quarterAngle q)
  unfold Y
  simp only [rotate_c]
  simpa only [Y,rotate_c_at] using hh

theorem reflect_maximizer {n : ℕ} (θ : Phase n)
    (hmax : ∀ σ,Y θ σ≤Y θ 0) : ∀ σ,Y (fun i=>-θ i) σ≤Y (fun i=>-θ i) 0 := by
  intro σ
  have hh := hmax (-σ)
  simpa only [Y,reflect_c_at,neg_zero] using hh

end KuramotoCore.Round12.Projective

#print axioms KuramotoCore.Round12.Projective.rotate_maximizer
#print axioms KuramotoCore.Round12.Projective.reflect_maximizer
