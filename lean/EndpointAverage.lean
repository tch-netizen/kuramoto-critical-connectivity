import EndpointKernel
import FarGlobalAverage
import QuarterMassBounds
import AnisotropicHessian

open scoped BigOperators
noncomputable section
namespace KuramotoCore.Round12.Endpoint
open FarGlobal
variable {n : ℕ}

def wave (k x y : ℝ) : ℝ := Real.sin (2*x)*Real.sin (2*y)*Real.cos (k*x-k*y)

def waveSum (φ : Phase n) (k : ℝ) : ℝ := ∑ i,∑ j,wave k (φ i) (φ j)

theorem waveSum_eq (φ : Phase n) (k : ℝ) :
    waveSum φ k = weightedOrderNormSq (fun i=>k*φ i) (fun i=>Real.sin (2*φ i)) := by
  have h (x y : ℝ) : wave k x y =
      Real.sin (2*x)*Real.cos (k*x)*(Real.sin (2*y)*Real.cos (k*y)) +
      Real.sin (2*x)*Real.sin (k*x)*(Real.sin (2*y)*Real.sin (k*y)) := by
    unfold wave
    rw [Real.cos_sub]
    ring
  unfold waveSum weightedOrderNormSq
  simp_rw [h,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
  ring

theorem waveSum_nonneg (φ : Phase n) (k : ℝ) : 0≤waveSum φ k := by
  rw [waveSum_eq]
  unfold weightedOrderNormSq
  positivity

theorem gauge_sine {θ : Phase n} {α R : ℝ} (hg : Gauge θ α R) :
    (∑i,Real.sin (4*(θ i-α)))=0 := by
  have he : orderNormSq (fun i=>4*(θ i-α))=(n:ℝ)^2*R^2 := by
    have hx : (fun i=>4*(θ i-α))=(fun i=>4*θ i-4*α) := by funext i; ring
    rw [hx,orderNormSq_sub_const (fun i=>4*θ i) (4*α),hg.norm]
  unfold orderNormSq cosOrder sinOrder at he
  rw [hg.real] at he
  exact sq_eq_zero_iff.mp (by linarith only [he] :
    (∑i,Real.sin (4*(θ i-α)))^2=0)

theorem waveSum_two {θ : Phase n} {α R : ℝ} (hg : Gauge θ α R) :
    waveSum (fun i=>θ i-α) 2=((n:ℝ)*(1-R)/2)^2 := by
  have h₁ (x : ℝ) : Real.sin (2*x)*Real.cos (2*x) = Real.sin (4*x)/2 := by
    rw [show 4*x=2*(2*x) by ring,Real.sin_two_mul (2*x)]
    ring
  have h₂ (x : ℝ) : Real.sin (2*x)*Real.sin (2*x) = (1-Real.cos (4*x))/2 := by
    rw [show 4*x=2*(2*x) by ring,Real.cos_two_mul]
    nlinarith only [Real.sin_sq_add_cos_sq (2*x)]
  rw [waveSum_eq]
  unfold weightedOrderNormSq
  simp only [h₁,h₂,← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hg.real,gauge_sine hg]
  ring

def corr (x y : ℝ) : ℝ :=
  22114/100000*wave 0 x y+17628/100000*wave 1 x y-
    3818/100000*wave 2 x y+667/100000*wave 3 x y

theorem corr_bound {θ : Phase n} {α R : ℝ} (hg : Gauge θ α R) :
    -(3818/100000)*((n:ℝ)*(1-R)/2)^2≤∑i,∑j,corr (θ i-α) (θ j-α) := by
  let φ : Phase n := fun i=>θ i-α
  simp only [corr,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  change _ ≤ 22114/100000*waveSum φ 0+17628/100000*waveSum φ 1-
    3818/100000*waveSum φ 2+667/100000*waveSum φ 3
  linarith only [waveSum_nonneg φ 0,waveSum_nonneg φ 1,waveSum_nonneg φ 3,
    show waveSum φ 2=((n:ℝ)*(1-R)/2)^2 from waveSum_two hg]

end KuramotoCore.Round12.Endpoint
end

#print axioms KuramotoCore.Round12.Endpoint.waveSum_two
#print axioms KuramotoCore.Round12.Endpoint.corr_bound
