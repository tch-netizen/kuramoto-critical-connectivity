import QuarterFloorPenalty

open scoped BigOperators
namespace KuramotoCore.QuarterKernel

theorem uniform_floor_bound (X t r scale : Fin 4→ℝ) (β : Fin 4→Fin 4→ℝ)
    (ω δ R : ℝ) (ht : ∀ i,0≤t i) (hX : ∀ i,X i≤1)
    (hnorm : (∑ i,X i*t i)=1) (hr : ∀ v,0≤r v) (hrsum : (∑ v,r v)=1)
    (hβ : ∀ v i,(3:ℝ)≤β v i) (hscale : ∀ v,scale v≤2)
    (hω : 1≤ω) (hδ : 0≤δ) (hR : 0≤R)
    (hpen : R+δ*(∑ v,r v*(∑ i,β v i*t i))≤(∑ v,r v*scale v)*(ω-1)) :
    δ≤(2/3:ℝ)*(ω-1) := by
  have ht1 : 1≤∑ i,t i := by
    calc
      1=∑ i,X i*t i := hnorm.symm
      _ ≤∑ i,1*t i := Finset.sum_le_sum
        (fun i _ => mul_le_mul_of_nonneg_right (hX i) (ht i))
      _ =∑ i,t i := by simp only [one_mul]
  have hb (v : Fin 4) : (3:ℝ)≤∑ i,β v i*t i := by
    have hh : (3:ℝ)*(∑ i,t i)≤∑ i,β v i*t i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hβ v i) (ht i))
    linarith only [hh,ht1]
  have hB : (3:ℝ)≤∑ v,r v*(∑ i,β v i*t i) := by
    calc
      (3:ℝ)=(∑ v,r v)*3 := by rw [hrsum]; ring
      _ =∑ v,r v*3 := by rw [Finset.sum_mul]
      _ ≤∑ v,r v*(∑ i,β v i*t i) := Finset.sum_le_sum
        (fun v _ => mul_le_mul_of_nonneg_left (hb v) (hr v))
  have hS : (∑ v,r v*scale v)≤(2:ℝ) := by
    calc
      (∑ v,r v*scale v)≤∑ v,r v*2 := Finset.sum_le_sum
        (fun v _ => mul_le_mul_of_nonneg_left (hscale v) (hr v))
      _ =(∑ v,r v)*2 := by rw [Finset.sum_mul]
      _ =2 := by rw [hrsum]; ring
  have h1 := mul_le_mul_of_nonneg_left hB hδ
  have h2 := mul_le_mul_of_nonneg_right hS (sub_nonneg.mpr hω)
  nlinarith only [hpen,hR,h1,h2]

end KuramotoCore.QuarterKernel
#print axioms KuramotoCore.QuarterKernel.uniform_floor_bound
