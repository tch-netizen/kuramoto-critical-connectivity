import TangentGeometry
import WeakTangentPhysicalDefs

open scoped BigOperators
noncomputable section
namespace KuramotoCore.QuarterKernel.WeakTangent
open Round12.TinyTrial Round12.Projective

variable {n : ℕ}

def pairAv (M : ℝ) (B : Finset (Fin n)) (j : Fin n→Fin 4) (p q : Fin 4)
    (F : Fin n→Fin n→ℝ) : ℝ :=
  av M (group B j p) (fun i=>av M (group B j q) (F i))

theorem pair_mono {M : ℝ} (hM : 0<M) {B : Finset (Fin n)} {j : Fin n→Fin 4} {p q : Fin 4}
    {F H : Fin n→Fin n→ℝ}
    (h : ∀ i∈group B j p,∀v∈group B j q,F i v≤H i v) :
    pairAv M B j p q F≤pairAv M B j p q H :=
  av_mono hM (fun i hi=>av_mono hM (h i hi))

theorem pair_add (M : ℝ) (B : Finset (Fin n)) (j : Fin n→Fin 4) (p q : Fin 4)
    (F H : Fin n→Fin n→ℝ) :
    pairAv M B j p q (fun i v=>F i v+H i v)=pairAv M B j p q F+pairAv M B j p q H := by
  simp only [pairAv,av_add]

theorem pair_sub (M : ℝ) (B : Finset (Fin n)) (j : Fin n→Fin 4) (p q : Fin 4)
    (F H : Fin n→Fin n→ℝ) :
    pairAv M B j p q (fun i v=>F i v-H i v)=pairAv M B j p q F-pairAv M B j p q H := by
  simp only [pairAv,av_sub]

theorem pair_scale (M : ℝ) (B : Finset (Fin n)) (j : Fin n→Fin 4) (p q : Fin 4)
    (r : ℝ) (F : Fin n→Fin n→ℝ) :
    pairAv M B j p q (fun i v=>r*F i v)=r*pairAv M B j p q F := by
  simp only [pairAv,mul_av]

theorem pair_swap (M : ℝ) (B : Finset (Fin n)) (j : Fin n→Fin 4) (p q : Fin 4)
    (F : Fin n→Fin n→ℝ) (h : ∀ i v,F i v=F v i) :
    pairAv M B j p q F=pairAv M B j q p F := by
  rw [pairAv,av_swap]
  exact av_congr (fun _ _=>av_congr (fun i _=>h i _))

theorem pair_quarter_decomp (M : ℝ) (B : Finset (Fin n)) (j : Fin n→Fin 4)
    (F : Fin n→Fin n→ℝ) (h : ∀ i v,F i v=F v i) :
    av M B (fun i=>av M B (F i))/2=
      ∑ p,(pairAv M B j p p F/2+pairAv M B j p (p+1) F+pairAv M B j p (p+2) F/2) := by
  let R := fun p q=>pairAv M B j p q F
  have hrow (p : Fin 4) :
      av M (group B j p) (fun i=>av M B (F i))=R p p+R p (p+1)+R p (p+2)+R p (p+3) := by
    simp_rw [av_four M B j _ p]
    simp only [R,pairAv,av_add]
  have hrot : (∑p:Fin 4,R p (p+3))=∑p:Fin 4,R p (p+1) := by
    have he (p : Fin 4) : R p (p+3)=R (p+3) (p+3+1) := by
      rw [show p+3+1=p by fin_cases p <;> decide]
      exact pair_swap M B j p _ F h
    simp_rw [he]
    exact Equiv.sum_comp (Equiv.addRight (3:Fin 4)) (fun p=>R p (p+1))
  rw [← av_groups M B j]
  simp_rw [hrow]
  change _=∑p,(R p p/2+R p (p+1)+R p (p+2)/2)
  simp only [Finset.sum_add_distrib,← Finset.sum_div]
  rw [hrot]
  ring

theorem pair_power (M : ℝ) (B : Finset (Fin n)) (j : Fin n→Fin 4)
    (t : Phase n) (p q : Fin 4) (k : ℕ) :
    pairAv M B j p q (fun i v=>(t i)^k+(t v)^k)=
      masses M B j q*mom M B j t k p+masses M B j p*mom M B j t k q := by
  simp only [pairAv,av_add,av_const,mul_av,mom,masses]

theorem pair_square (M : ℝ) (B : Finset (Fin n)) (j : Fin n→Fin 4)
    (t : Phase n) (p : Fin 4) :
    pairAv M B j p p (fun i v=>(t i-t v)^2)=
      2*(masses M B j p*mom M B j t 2 p-(mom M B j t 1 p)^2) := by
  have he (i v : Fin n) : (t i-t v)^2=(t i)^2+(t v)^2-2*t i*t v := by ring
  simp_rw [he]
  rw [pair_sub,pair_power]
  simp only [pairAv,mul_av,av_mul,mom,pow_one]
  ring

theorem pair_edgeFull (M : ℝ) (B : Finset (Fin n)) (j : Fin n→Fin 4)
    (t : Phase n) (p : Fin 4) :
    pairAv M B j p (p+1) (fun i v=>edgePoly (masses M B j) p (t i) (t v))=
      edgeFull (masses M B j) (mom M B j t 1) (mom M B j t 2) (mom M B j t 3) p := by
  simp only [edgePoly_expansion,pairAv,av_add,av_sub,av_const,av_mul,mul_av,
    edgeFull,mom,masses,pow_one]
  ring

end KuramotoCore.QuarterKernel.WeakTangent
end

#print axioms KuramotoCore.QuarterKernel.WeakTangent.pair_edgeFull
