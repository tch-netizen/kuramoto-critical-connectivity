import WeightedRootGeneric
import WeakShiftFlow

open scoped BigOperators
namespace KuramotoCore.QuarterKernel

theorem weakShift_sum_four (f : Fin 4 → ℝ) :
    (∑i,f i)=f 0+f 1+f 2+f 3 := by
  simp only [Fin.sum_univ_succ]
  change f 0+(f 1+(f 2+(f 3+0)))=_
  ring

theorem weakShift_penalty (flow r : Fin 4 → ℝ) (η : Fin 4 → Fin 4 → ℝ)
    (G N : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hr : ∀ v,0≤r v) (hs : (∑v,r v)=1)
    (hη : ∀ i e,0≤η i e) (hN : ∀ i v w,0≤N i v w)
    (hflow : ∀ e,0≤flow e) (hm : ∀ i v,v≠2 → (1/2000:ℝ)≤N i v v) (i : Fin 4) :
    (1-r 2)^2/6000≤certificateRemainder flow r η G N i := by
  let W := fun v w=>N i v w*r v*r w
  have hw (v w : Fin 4) : 0≤W v w := mul_nonneg (mul_nonneg (hN i v w) (hr v)) (hr w)
  have hd (v : Fin 4) : W v v≤∑w,W v w :=
    Finset.single_le_sum (fun w _=>hw v w) (Finset.mem_univ v)
  have hdiag : (∑v,W v v)≤nonnegativePolynomial (N i) r :=
    Finset.sum_le_sum (fun v _=>hd v)
  have hp (v : Fin 4) (hv : v≠2) : (r v)^2/2000≤W v v := by
    dsimp [W]
    linarith only [mul_le_mul_of_nonneg_right (hm i v hv) (sq_nonneg (r v))]
  have hg := gramPolynomial_nonneg (G i) r
  have hf : 0≤∑e,η i e*flow e := Finset.sum_nonneg (fun e _=>mul_nonneg (hη i e) (hflow e))
  rw [weakShift_sum_four] at hdiag hs
  have he : 1-r 2=r 0+r 1+r 3 := by linarith only [hs]
  rw [he]
  unfold certificateRemainder
  linarith only [hp 0 (by decide),hp 1 (by decide),hp 3 (by decide),hw 2 2,hdiag,hg,hf,
    sq_nonneg (r 0-r 1),sq_nonneg (r 0-r 3),sq_nonneg (r 1-r 3)]

noncomputable def weakShiftSize (scale : Fin 4→ℝ) (β γ : Fin 4→Fin 4→ℝ)
    (H : Fin 4→Fin 4→Fin 4→ℝ) : ℝ :=
  ∑v,∑i,(|scale v|+|β v i|+|γ v i|+∑j,|H v i j|)

theorem weakShiftSize_nonneg (scale : Fin 4→ℝ) (β γ : Fin 4→Fin 4→ℝ)
    (H : Fin 4→Fin 4→Fin 4→ℝ) : 0≤weakShiftSize scale β γ H := by
  unfold weakShiftSize
  positivity

theorem weakShiftSize_entry (scale : Fin 4→ℝ) (β γ : Fin 4→Fin 4→ℝ)
    (H : Fin 4→Fin 4→Fin 4→ℝ) (v i : Fin 4) :
    |scale v|+|β v i|+|γ v i|+(∑j,|H v i j|)≤weakShiftSize scale β γ H := by
  let f := fun v i => |scale v|+|β v i|+|γ v i|+(∑j,|H v i j|)
  have h (v i : Fin 4) : 0≤f v i := by dsimp [f]; positivity
  have h1 : f v i≤∑j,f v j := Finset.single_le_sum (fun j _=>h v j) (Finset.mem_univ i)
  have h2 : (∑j,f v j)≤∑w,∑j,f w j :=
    Finset.single_le_sum (fun w _=>Finset.sum_nonneg (fun j _=>h w j)) (Finset.mem_univ v)
  exact h1.trans h2

theorem weakShift_slope (scale : Fin 4→ℝ) (β γ : Fin 4→Fin 4→ℝ)
    (H : Fin 4→Fin 4→Fin 4→ℝ) (X Y lo hi lo' hi' : Fin 4→ℝ)
    (K L : ℝ) (hK : weakShiftSize scale β γ H≤K) (hL : 0≤L)
    (hX : ∀i,|X i-Y i|≤L) (hlo : ∀i,|lo i-lo' i|≤L) (hhi : ∀i,|hi i-hi' i|≤L)
    (v i : Fin 4) :
    linearSlope (fun _=>0) (β v) (γ v) (H v) X lo hi i+scale v*X i ≤
    linearSlope (fun _=>0) (β v) (γ v) (H v) Y lo' hi' i+scale v*Y i+K*L := by
  have hc (x a b : ℝ) (h : |a-b|≤L) : x*a-x*b≤|x| * L := by
    rw [← mul_sub]
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left h (abs_nonneg _)))
  have hs : (∑j,H v i j*X j)-(∑j,H v i j*Y j)≤(∑j,|H v i j|)*L := by
    rw [← Finset.sum_sub_distrib,Finset.sum_mul]
    exact Finset.sum_le_sum (fun j _=>hc _ _ _ (hX j))
  have hb := hc (β v i) (lo' i) (lo i) (by rw [abs_sub_comm]; exact hlo i)
  have hg := hc (γ v i) (hi i) (hi' i) (hhi i)
  have ha := hc (scale v) (X i) (Y i) (hX i)
  have hu := mul_le_mul_of_nonneg_right ((weakShiftSize_entry scale β γ H v i).trans hK) hL
  unfold linearSlope
  linarith only [hs,hb,hg,ha,hu]

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.weakShift_penalty
#print axioms KuramotoCore.QuarterKernel.weakShift_slope
