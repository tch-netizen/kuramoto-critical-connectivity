import WeightedCertificateRemainder

open scoped BigOperators
namespace KuramotoCore.QuarterKernel

/-- At rational vertices the response is the only potentially negative term. -/
theorem weighted_gram_response_lower (X lo hi β γ t z C : Fin 4→ℝ)
    (ω : ℝ) (G : Fin 4→Fin 2→Fin 2→ℝ) (δ sign : Fin 4→ℝ)
    (GC GS : Fin 5→Fin 5→ℝ)
    (hβ : ∀ i,0≤β i) (hγ : ∀ i,0≤γ i)
    (hlo : ∀ i,lo i*t i≤z i) (hhi : ∀ i,z i≤hi i*t i)
    (hcov : ∀ e y,0≤covarianceQuad X t z C e y) :
    responsePair (gramMatrix GC) X t (cosineMoment z C) ω+
      responsePair (gramMatrix GS) X t (sineMoment z C) ω≤
    certificateValue X lo hi (fun _ => 0) β γ G δ sign GC GS t z C ω := by
  have hl : 0≤∑ i,(β i*(z i-lo i*t i)+γ i*(hi i*t i-z i)) :=
    Finset.sum_nonneg (fun i _ => add_nonneg
      (mul_nonneg (hβ i) (sub_nonneg.mpr (hlo i)))
      (mul_nonneg (hγ i) (sub_nonneg.mpr (hhi i))))
  have hc : 0≤∑ e,∑ k,covarianceQuad X t z C e (fun i => G e i k) :=
    Finset.sum_nonneg (fun e _ => Finset.sum_nonneg (fun _ _ => hcov e _))
  have hd : 0≤∑ e,|δ e| * covarianceQuad X t z C e ![1,sign e] :=
    Finset.sum_nonneg (fun e _ => mul_nonneg (abs_nonneg _) (hcov e _))
  rw [responsePair_gram,responsePair_gram]
  simp only [certificateValue,zero_mul,zero_add]
  linarith only [hl,hc,hd]

/-- At the algebraic vertex, cancel both moment coefficients exactly while
keeping the signed response. -/
theorem weighted_critical_response_lower (X lo hi β γ t z C : Fin 4→ℝ)
    (ω : ℝ) (D : Fin 4→Fin 2→Fin 2→ℝ) (YC YS : Fin 5→Fin 5→ℝ)
    (hβ : ∀ i,0≤β i) (hγ : ∀ i,0≤γ i)
    (hlo : ∀ i,lo i*t i≤z i) (hhi : ∀ i,z i≤hi i*t i)
    (hcov : ∀ e,0≤covariancePair (D e) X t z C e)
    (hZ : ∀ i,matrixZ β γ D YC YS i=0)
    (hC : ∀ e,matrixC D YC YS e=0) :
    responsePair YC X t (cosineMoment z C) ω+responsePair YS X t (sineMoment z C) ω≤
      (YC 0 0+YS 0 0)*ω+
      ∑i,linearSlope (fun _ => 0) β γ (matrixH D YC YS) X lo hi i*t i := by
  have hid := matrixCertificate_identity X lo hi β γ D YC YS t z C ω
  simp only [hZ,hC,zero_mul,Finset.sum_const_zero,add_zero] at hid
  have hl : 0≤∑ i,(β i*(z i-lo i*t i)+γ i*(hi i*t i-z i)) :=
    Finset.sum_nonneg (fun i _ => add_nonneg
      (mul_nonneg (hβ i) (sub_nonneg.mpr (hlo i)))
      (mul_nonneg (hγ i) (sub_nonneg.mpr (hhi i))))
  have hc : 0≤∑e,covariancePair (D e) X t z C e :=
    Finset.sum_nonneg (fun e _ => hcov e)
  unfold matrixCertificate at hid
  linarith only [hid,hl,hc]

/-- A single weighted lower estimate, after subtracting the common floor
penalty, supplies the premise of the aggregate remainder identity. -/
theorem weighted_root_floor_gain (X lo hi t z C r scale : Fin 4→ℝ)
    (β γ : Fin 4→Fin 4→ℝ) (H : Fin 4→Fin 4→Fin 4→ℝ)
    (YC YS : Fin 4→Fin 5→Fin 5→ℝ) (ω δ ε : ℝ)
    (hr : ∀ v,0≤r v)
    (hvertex : ∀ v,responsePair (YC v) X t (cosineMoment z C) ω+
      responsePair (YS v) X t (sineMoment z C) ω≤
      scale v*ω+∑i,linearSlope (fun _ => 0) (β v) (γ v) (H v) X
        (fun j => lo j+δ) hi i*t i)
    (hresponse : -ε≤
      responsePair (fun i j => ∑v,r v*YC v i j) X t (cosineMoment z C) ω+
      responsePair (fun i j => ∑v,r v*YS v i j) X t (sineMoment z C) ω) :
    δ*(∑v,r v*(∑i,β v i*t i))-ε≤
      ∑v,r v*(scale v*ω+∑i,linearSlope (fun _ => 0) (β v) (γ v) (H v) X lo hi i*t i) := by
  have hstep (v : Fin 4) :
      δ*(∑i,β v i*t i)+(responsePair (YC v) X t (cosineMoment z C) ω+
        responsePair (YS v) X t (sineMoment z C) ω)≤
      scale v*ω+∑i,linearSlope (fun _ => 0) (β v) (γ v) (H v) X lo hi i*t i := by
    have he (i : Fin 4) :
        linearSlope (fun _ => 0) (β v) (γ v) (H v) X lo hi i*t i=
        linearSlope (fun _ => 0) (β v) (γ v) (H v) X (fun j => lo j+δ) hi i*t i+
        δ*(β v i*t i) := by unfold linearSlope; ring
    simp_rw [he]
    rw [Finset.sum_add_distrib,← Finset.mul_sum]
    linarith only [hvertex v]
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun v _ =>
    mul_le_mul_of_nonneg_left (hstep v) (hr v))
  rw [responsePair_weighted,responsePair_weighted] at hresponse
  have he (v : Fin 4) : r v*(δ*(∑i,β v i*t i)+(responsePair (YC v) X t (cosineMoment z C) ω+
        responsePair (YS v) X t (sineMoment z C) ω)) =
      δ*(r v*(∑i,β v i*t i))+
      (r v*responsePair (YC v) X t (cosineMoment z C) ω+
        r v*responsePair (YS v) X t (sineMoment z C) ω) := by ring
  simp_rw [he] at hh
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib] at hh
  linarith only [hh,hresponse]

theorem weighted_root_penalty_bound (X t r scale : Fin 4→ℝ) (β : Fin 4→Fin 4→ℝ)
    (ω δ ε R : ℝ) (ht : ∀ i,0≤t i) (hX : ∀ i,X i≤1)
    (hnorm : (∑ i,X i*t i)=1) (hr : ∀ v,0≤r v) (hrsum : (∑ v,r v)=1)
    (hβ : ∀ v i,(3:ℝ)≤β v i) (hscale : ∀ v,scale v≤2)
    (hω : 1≤ω) (hδ : 0≤δ) (hR : 0≤R)
    (hpen : R+δ*(∑ v,r v*(∑ i,β v i*t i))≤(∑ v,r v*scale v)*(ω-1)+ε) :
    3*δ≤2*(ω-1)+ε := by
  have hb (v : Fin 4) : (3:ℝ)≤∑ i,β v i*t i := by
    calc
      (3:ℝ) = 3*(∑ i,X i*t i) := by rw [hnorm,mul_one]
      _ ≤ ∑i,β v i*t i := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith only [hβ v i,hX i]) (ht i)
  have hB := Finset.sum_le_sum (s:=Finset.univ)
    (fun v _ => mul_le_mul_of_nonneg_left (hb v) (hr v))
  have hS := Finset.sum_le_sum (s:=Finset.univ)
    (fun v _ => mul_le_mul_of_nonneg_left (hscale v) (hr v))
  rw [← Finset.sum_mul,hrsum,one_mul] at hB hS
  have h1 := mul_le_mul_of_nonneg_left hB hδ
  have h2 := mul_le_mul_of_nonneg_right hS (sub_nonneg.mpr hω)
  linarith only [hpen,hR,h1,h2]

end KuramotoCore.QuarterKernel
#print axioms KuramotoCore.QuarterKernel.weighted_gram_response_lower
#print axioms KuramotoCore.QuarterKernel.weighted_critical_response_lower
#print axioms KuramotoCore.QuarterKernel.weighted_root_floor_gain
#print axioms KuramotoCore.QuarterKernel.weighted_root_penalty_bound
