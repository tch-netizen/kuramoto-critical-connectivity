import WeakTangentDefs
import TinyGroupMoments
import ProjectiveGraphWeights

open scoped BigOperators
noncomputable section
namespace KuramotoCore.QuarterKernel.WeakTangent
open Round12.TinyTrial Round12.Projective

variable {n : ℕ}

def av (M : ℝ) (B : Finset (Fin n)) (f : Phase n) : ℝ := (∑ i∈B,f i)/M

def masses (M : ℝ) (B : Finset (Fin n)) (j : Fin n→Fin 4) (l : Fin 4) : ℝ :=
  ((group B j l).card:ℝ)/M

def mom (M : ℝ) (B : Finset (Fin n)) (j : Fin n→Fin 4) (t : Phase n) (k : ℕ) (l : Fin 4) : ℝ :=
  av M (group B j l) (fun i=>(t i)^k)

def total (M : ℝ) (B : Finset (Fin n)) (t : Phase n) (k : ℕ) : ℝ :=
  av M B (fun i=>(t i)^k)

def externalMass (M : ℝ) (B : Finset (Fin n)) : ℝ := ((outside B).card:ℝ)/M

def oppRow (M : ℝ) (G : Graph n) (B : Finset (Fin n)) (j : Fin n→Fin 4) (i : Fin n) : ℝ :=
  av M (group B j (j i+2)) (fun v=>closedEdge G i v)

def oppMass (M : ℝ) (G : Graph n) (B : Finset (Fin n)) (j : Fin n→Fin 4) : ℝ :=
  av M B (oppRow M G B j)/2

theorem av_congr {M : ℝ} {B : Finset (Fin n)} {f g : Phase n} (h : ∀i∈B,f i=g i) :
    av M B f=av M B g := by
  unfold av
  rw [Finset.sum_congr rfl h]

theorem av_mono {M : ℝ} (hM : 0<M) {B : Finset (Fin n)} {f g : Phase n}
    (h : ∀i∈B,f i≤g i) : av M B f≤av M B g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) hM.le

theorem av_nonneg {M : ℝ} (hM : 0<M) {B : Finset (Fin n)} {f : Phase n}
    (h : ∀i∈B,0≤f i) : 0≤av M B f :=
  div_nonneg (Finset.sum_nonneg h) hM.le

theorem abs_av_le {M : ℝ} (hM : 0<M) {B : Finset (Fin n)} {f g : Phase n}
    (h : ∀i∈B,|f i|≤g i) : |av M B f|≤av M B g := by
  unfold av
  rw [abs_div,abs_of_pos hM]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum h)) hM.le

theorem av_add (M : ℝ) (B : Finset (Fin n)) (f g : Phase n) :
    av M B (fun i=>f i+g i)=av M B f+av M B g := by
  simp only [av,Finset.sum_add_distrib,add_div]

theorem av_sub (M : ℝ) (B : Finset (Fin n)) (f g : Phase n) :
    av M B (fun i=>f i-g i)=av M B f-av M B g := by
  simp only [av,Finset.sum_sub_distrib,sub_div]

theorem av_mul (M : ℝ) (B : Finset (Fin n)) (f : Phase n) (r : ℝ) :
    av M B (fun i=>f i*r)=av M B f*r := by
  rw [av,← Finset.sum_mul,av]
  ring

theorem mul_av (M : ℝ) (B : Finset (Fin n)) (r : ℝ) (f : Phase n) :
    av M B (fun i=>r*f i)=r*av M B f := by
  rw [av,← Finset.mul_sum,av]
  ring

theorem av_const (M : ℝ) (B : Finset (Fin n)) (r : ℝ) :
    av M B (fun _=>r)=((B.card:ℝ)/M)*r := by
  rw [av,Finset.sum_const,nsmul_eq_mul]
  ring

theorem av_swap (M : ℝ) (B C : Finset (Fin n)) (f : Fin n→Fin n→ℝ) :
    av M B (fun i=>av M C (f i))=av M C (fun j=>av M B (fun i=>f i j)) := by
  simp only [av,← Finset.sum_div]
  rw [Finset.sum_comm]

theorem av_groups (M : ℝ) (B : Finset (Fin n)) (j : Fin n→Fin 4) (f : Phase n) :
    (∑ l,av M (group B j l) f)=av M B f := by
  simp only [av,← Finset.sum_div,sum_by_group]

theorem mom_sum (M : ℝ) (B : Finset (Fin n)) (j : Fin n→Fin 4) (t : Phase n) (k : ℕ) :
    (∑l,mom M B j t k l)=total M B t k :=
  av_groups M B j (fun i=>(t i)^k)

end KuramotoCore.QuarterKernel.WeakTangent
end

#print axioms KuramotoCore.QuarterKernel.WeakTangent.mom_sum
