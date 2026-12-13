import RootMassGeometry
import QuarterNormalizedGeometry

open scoped BigOperators
namespace KuramotoCore.QuarterKernel

noncomputable def weakShift (X : Fin 4 → ℝ) (Δ : ℝ) (i : Fin 4) : ℝ :=
  (1-200*Δ)*X i+(200*Δ)/4

theorem weakShift_close (X : Fin 4 → ℝ) (Δ : ℝ) (hΔ : 0≤Δ)
    (hX : ∀i,0≤X i ∧ X i≤1) (i : Fin 4) :
    |weakShift X Δ i-X i|≤200*Δ := by
  unfold weakShift
  rw [abs_le]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left (hX i).2 hΔ,hΔ]
  · nlinarith only [mul_nonneg hΔ (hX i).1,hΔ]

theorem weakShift_order (X : Fin 4 → ℝ) (Δ : ℝ) (hd : Δ≤1/100000)
    {i j : Fin 4} (h : X i≤X j) : weakShift X Δ i≤weakShift X Δ j := by
  exact add_le_add (mul_le_mul_of_nonneg_left h (by linarith : 0≤1-200*Δ)) le_rfl

theorem weakShift_scalar (μ Δ x y z : ℝ)
    (hμ : 6929/10000≤μ) (hμu : μ≤693/1000)
    (hΔ : 0≤Δ) (hd : Δ≤1/100000)
    (hxl : 1/4≤x) (hxu : x≤308/1000)
    (hy : 0≤y) (hz : 0≤z) (hprod : x*(μ-Δ-x)/2≤y*z) :
    ((1-200*Δ)*x+(200*Δ)/4)*(μ-((1-200*Δ)*x+(200*Δ)/4))/2 ≤
      ((1-200*Δ)*y+(200*Δ)/4)*((1-200*Δ)*z+(200*Δ)/4) := by
  have hsum : 470/1000 ≤ y+z := by
    have hh : 5536/100000≤y*z := by
      nlinarith only [hprod,hμ,hd,mul_nonneg (sub_nonneg.mpr hxl)
        (show 0≤μ-Δ-x-1/4 by linarith only [hμ,hd,hxu])]
    by_contra! hh'
    nlinarith only [hh,sq_nonneg (y-z),mul_nonneg (add_nonneg hy hz)
      (sub_nonneg.mpr hh'.le),hh']
  have hm : 1/1000≤(y+z)/4+x/4-μ*x/2-μ/8 := by
    nlinarith only [hsum,hxu,hμu,mul_le_mul_of_nonneg_right hμu
      (show 0≤x by linarith only [hxl])]
  have hu : 0≤1/16-(μ-1/4)/8 := by linarith only [hμu]
  have hp : -(154/1000)*Δ≤y*z-x*(μ-x)/2 := by
    nlinarith only [hprod,mul_le_mul_of_nonneg_right hxu hΔ]
  have h1 : 0≤1-200*Δ := by linarith only [hd]
  have h2 : 0≤200*Δ := by positivity
  have h3 : 0≤(1-200*Δ)*(-(154/1000)*Δ)+(200*Δ)*(1/1000) := by
    nlinarith only [sq_nonneg Δ,hΔ]
  have h4 := mul_nonneg h1 h3
  have h5 := mul_le_mul_of_nonneg_left hp (sq_nonneg (1-200*Δ))
  have h6 := mul_le_mul_of_nonneg_left hm (mul_nonneg h1 h2)
  have h7 := mul_nonneg (sq_nonneg (200*Δ)) hu
  linarith only [h4,h5,h6,h7]

theorem weakShift_flow (X : Fin 4 → ℝ) (F Δ : ℝ)
    (hΔ : 0≤Δ) (hd : Δ≤1/100000)
    (hX : ∀ i,0<X i) (hs : (∑i,X i)=1) (hmax : ∀ i,X i≤X 0)
    (hF : ∀ i,X i*(S7Explicit.mu0-Δ-X i)/2≤F ∧ F≤X i*X (i+1)) :
    let Y := weakShift X Δ
    (∀ i,0<Y i) ∧ (∑i,Y i)=1 ∧
    (∀ i,Y i*(S7Explicit.mu0-Y i)/2≤Y 0*(S7Explicit.mu0-Y 0)/2 ∧
      Y 0*(S7Explicit.mu0-Y 0)/2≤Y i*Y (i+1)) := by
  let μ := S7Explicit.mu0
  let Y := weakShift X Δ
  have hμ : 6929/10000≤μ := by dsimp [μ]; linarith only [S7Explicit.mu0_bounds.1]
  have hμu : μ≤693/1000 := by dsimp [μ]; linarith only [S7Explicit.mu0_bounds.2]
  obtain ⟨hn1,hn3⟩ := common_flow_neighbor_bounds (μ-Δ) F X hX hF
  have hsum : X 0+X 1+X 2+X 3=1 := by
    have hh := hs
    simp only [Fin.sum_univ_succ] at hh
    change X 0+(X 1+(X 2+(X 3+0)))=1 at hh
    linarith only [hh]
  have hxl : 1/4≤X 0 := by linarith only [hsum,hmax 1,hmax 2,hmax 3]
  have hxu : X 0≤308/1000 := by
    have h2 : μ-Δ≤X 2+2*X 3 := hn1 2
    have h3 : μ-Δ≤X 2+2*X 1 := hn3 2
    linarith only [hsum,h2,h3,hμ,hd]
  have hu : Y 0≤308/1000 := by
    dsimp [Y,weakShift]
    linarith only [hΔ,mul_le_mul_of_nonneg_left hxu
      (show 0≤1-200*Δ by linarith only [hd])]
  refine ⟨?_,?_,?_⟩
  · intro i
    exact add_pos_of_pos_of_nonneg (mul_pos (by linarith only [hd]) (hX i))
      (by positivity)
  · simp only [weakShift,Finset.sum_add_distrib,← Finset.mul_sum,hs,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
    ring
  · intro i
    have hi : Y i≤Y 0 := weakShift_order X Δ hd (hmax i)
    change Y i*(μ-Y i)/2≤Y 0*(μ-Y 0)/2 ∧ Y 0*(μ-Y 0)/2≤Y i*Y (i+1)
    constructor
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hi)
        (show 0≤μ-Y i-Y 0 by linarith only [hi,hu,hμ])]
    · exact weakShift_scalar μ Δ (X 0) (X i) (X (i+1)) hμ hμu hΔ hd hxl hxu
        (hX i).le (hX (i+1)).le ((hF 0).1.trans (hF i).2)

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.weakShift_flow
