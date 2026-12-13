import QuadrupoleWeights
import QuadrupoleTrial

noncomputable section

namespace KuramotoCore.Round12.Quadrupole

open Projective

variable {n : ℕ}

def pairVariance (G : Graph n) (q : ℝ) (v : Phase n) (b : ℝ) : ℝ :=
  ∑i,∑j,padded G q i j*(v i+v j-2*b)^2

theorem pairVariance_nonneg (G : Graph n) (q : ℝ)
    (hmiss : ∀i,missingCount G i≤q) (v : Phase n) (b : ℝ) :
    0≤pairVariance G q v b :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (padded_nonneg G q hmiss i j) (sq_nonneg _)

theorem padded_axis_sum (G : Graph n) (q : ℝ) (θ : Phase n) (φ b : ℝ) :
    2*(∑i,∑j,padded G q i j*((Real.cos (θ i-θ j)-1)*(axis θ φ i*axis θ φ j)))=
    4*q*(∑i,(axis θ φ i-b)^2)-
      pairVariance G q (axis θ φ) b-torqueCost G q θ := by
  have ht (i j : Fin n) :
      2*(padded G q i j*((Real.cos (θ i-θ j)-1)*(axis θ φ i*axis θ φ j)))=
        2*(padded G q i j*(axis θ φ i-b)^2)+2*(padded G q i j*(axis θ φ j-b)^2)-
        padded G q i j*(axis θ φ i+axis θ φ j-2*b)^2-
        padded G q i j*Real.sin (θ i-θ j)^2 := by
    have hw := axis_complement_pair (θ i-φ) (θ j-φ)
    rw [show θ i-φ-(θ j-φ)=θ i-θ j by ring] at hw
    dsimp only [axis]
    linear_combination padded G q i j * hw
  have hs := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ =>
    Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _ => ht i j))
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at hs
  rw [padded_left G q (fun i => (axis θ φ i-b)^2),
    padded_right G q (fun i => (axis θ φ i-b)^2)] at hs
  unfold pairVariance torqueCost
  linarith only [hs]

/-- An exact identity retaining all the nonnegative terms before any moment estimate. -/
theorem localMinimum_axis_balance (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (q φ b : ℝ) :
    2*weightedOrderNormSq θ (axis θ φ)+
      2*hessianForm G θ (axis θ φ)+pairVariance G q (axis θ φ) b+torqueCost G q θ=
    2*(∑i,axis θ φ i)^2+4*q*(∑i,(axis θ φ i-b)^2) := by
  have ht (i j : Fin n) :
      closedEdge G i j*((1-Real.cos (θ i-θ j))*(axis θ φ i*axis θ φ j))=
        (1-Real.cos (θ i-θ j))*(axis θ φ i*axis θ φ j)+
        padded G q i j*((Real.cos (θ i-θ j)-1)*(axis θ φ i*axis θ φ j)) := by
    by_cases he : i=j
    · subst j
      simp
    · rw [padded,if_neg he]
      ring
  have hs := localMinimum_axis_identity G h φ
  simp_rw [ht,Finset.sum_add_distrib] at hs
  rw [complete_axis_sum] at hs
  linarith only [hs,padded_axis_sum G q θ φ b]

theorem centered_squares (v : Phase n) (b : ℝ)
    (hb : (n:ℝ)*b=∑i,v i) :
    (n:ℝ)*(∑i,(v i-b)^2)=(n:ℝ)*(∑i,v i^2)-(∑i,v i)^2 := by
  have he (i : Fin n) : (v i-b)^2=v i^2-2*b*v i+b^2 := by ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← hb]
  ring

def axisMean (θ : Phase n) (φ : ℝ) : ℝ := (∑i,axis θ φ i)/(n:ℝ)

theorem localMinimum_axis_centered (hn : 0<n) (G : Graph n) {θ : Phase n}
    (h : IsLocalMinimum G θ) (q φ : ℝ) :
    (n:ℝ)*(2*weightedOrderNormSq θ (axis θ φ)+
      2*hessianForm G θ (axis θ φ)+
      pairVariance G q (axis θ φ) (axisMean θ φ)+torqueCost G q θ)=
    2*((n:ℝ)-2*q)*(∑i,axis θ φ i)^2+4*q*(n:ℝ)*(∑i,axis θ φ i^2) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hb : (n:ℝ)*axisMean θ φ=∑i,axis θ φ i := by
    rw [axisMean,mul_div_cancel₀ _ hn'.ne']
  rw [localMinimum_axis_balance G h q φ]
  linear_combination 4*q*centered_squares (axis θ φ) (axisMean θ φ) hb

end KuramotoCore.Round12.Quadrupole
end

#print axioms KuramotoCore.Round12.Quadrupole.localMinimum_axis_centered
