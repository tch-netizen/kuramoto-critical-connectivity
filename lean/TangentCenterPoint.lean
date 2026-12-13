import TangentFourthPoint
import TangentDebtSum

open scoped BigOperators
noncomputable section
namespace KuramotoCore.QuarterKernel.WeakTangent
open Round12.TinyTrial Round12.Projective

def squareAt (q p : Fin 4) (x : ℝ) : ℝ := if p=q then x^2 else 0

def faceSquare (p : Fin 4) (x : ℝ) : ℝ := squareAt 1 p x+squareAt 3 p x

theorem faceSquare_nonneg (p : Fin 4) (x : ℝ) : 0≤faceSquare p x := by
  unfold faceSquare squareAt
  split_ifs <;> positivity

theorem squareAt_mean {n : ℕ} (M : ℝ) (B : Finset (Fin n))
    (j : Fin n→Fin 4) (t : Phase n) (q : Fin 4) :
    av M B (fun i=>squareAt q (j i) (t i))=mom M B j t 2 q := by
  simp only [av,squareAt,mom,group,Finset.sum_filter]

theorem center_to_face (x y : ℝ) :
    x^2≤2*(x+w*y)^2+4*y^2 := by
  have hh := mul_le_mul_of_nonneg_right w_sq.2 (sq_nonneg y)
  nlinarith only [hh,sq_nonneg (x+2*w*y)]

theorem center_missing (p : Fin 4) (x y : ℝ) :
    squareAt 0 p x+squareAt 0 (p+1) y≤
      2*missingDebt p x y+4*(faceSquare p x+faceSquare (p+1) y) := by
  fin_cases p
  · change x^2+0≤2*(x+w*y)^2+4*((0+0)+(y^2+0))
    simpa using center_to_face x y
  · change (0:ℝ)+0≤2*(x^2+y^2)+4*((x^2+0)+(0+0))
    nlinarith only [sq_nonneg x,sq_nonneg y]
  · change (0:ℝ)+0≤2*(x^2+y^2)+4*((0+0)+(0+y^2))
    nlinarith only [sq_nonneg x,sq_nonneg y]
  · change 0+y^2≤2*(y+w*x)^2+4*((0+x^2)+(0+0))
    simpa using center_to_face y x

theorem missRow_three {n : ℕ} {M : ℝ} (hM : 0<M) (G : Graph n)
    (B : Finset (Fin n)) (j : Fin n→Fin 4) (hs : shift (masses M B j)≤1/10^30) (i : Fin n) :
    missRow M G B j i≤3 := by
  have he (q : Fin 4) : miss M G B j i q≤3/2 := by
    have hd := (abs_le.mp ((delta_bound (masses M B j) q).trans hs)).2
    have hs0 : mStar q≤1 := by
      unfold mStar
      split
      · exact d_box.2.trans (by norm_num)
      · exact le_rfl
    unfold delta at hd
    have h0 : 0≤av M (group B j q) (fun v=>closedEdge G i v) :=
      av_nonneg hM (fun v _=>closedEdge_nonneg G i v)
    rw [miss_eq]
    linarith only [hd,hs0,h0]
  unfold missRow
  linarith only [he (j i+1),he (j i+3)]

theorem center_miss_bound {n : ℕ} {M : ℝ} (hM : 0<M) (G : Graph n)
    (B : Finset (Fin n)) (j : Fin n→Fin 4) (t : Phase n) (hs : shift (masses M B j)≤1/10^30) :
    av M B (fun i=>missRow M G B j i*squareAt 0 (j i) (t i))≤
      2*(∑p,debtPair M G B j t p)+12*(mom M B j t 2 1+mom M B j t 2 3) := by
  let f : Phase n := fun i=>faceSquare (j i) (t i)
  let g : Phase n := fun i=>squareAt 0 (j i) (t i)
  have hf : av M B f=mom M B j t 2 1+mom M B j t 2 3 := by
    dsimp [f,faceSquare]
    rw [av_add,squareAt_mean,squareAt_mean]
  have ha : av M B (fun i=>missRow M G B j i*f i)≤av M B (fun i=>3*f i) :=
    av_mono hM (fun i _=>mul_le_mul_of_nonneg_right
      (missRow_three hM G B j hs i) (faceSquare_nonneg _ _))
  rw [mul_av,hf] at ha
  have hb : av M B (fun i=>missRow M G B j i*g i)≤
      2*(∑p,debtPair M G B j t p)+4*av M B (fun i=>missRow M G B j i*f i) := by
    rw [← missRow_weighted M G B j g,← missRow_weighted M G B j f,
      Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p _
    unfold debtPair
    rw [← mul_av,← mul_av,← av_add]
    apply av_mono hM
    intro i hi
    rw [← mul_av,← mul_av,← av_add]
    apply av_mono hM
    intro v hv
    dsimp only [f,g]
    rw [(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hv).2]
    linarith only [mul_le_mul_of_nonneg_left (center_missing p (t i) (t v))
      (sub_nonneg.mpr (closedEdge_le_one G i v))]
  exact hb.trans (add_le_add le_rfl (by linarith only [ha]))

end KuramotoCore.QuarterKernel.WeakTangent
end

#print axioms KuramotoCore.QuarterKernel.WeakTangent.center_miss_bound
