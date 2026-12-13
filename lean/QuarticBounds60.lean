import QuarticFormBridge
import WeightedOrientationTransport
import QuadrupoleCap

open scoped BigOperators
noncomputable section
namespace KuramotoCore.Round12.Quartic
open Projective

variable {n : ℕ}
namespace R60

def unitScale : ℤ := 100000000
def cap (i : ℤ) : ℤ :=
  if i=1 then 1322500 else if i=2 then 5216656 else if i=4 then 36000000 else unitScale

def Box (θ : Phase n) : Prop :=
  ∀k : ℤ,(unitScale:ℝ)*power θ k≤cap k

theorem power_of_sqrt_bound (hn : 0<n) (θ : Phase n) (k : ℤ) (u : ℝ)
    (h : Real.sqrt (orderNormSq (fun x=>k*θ x))≤u*n) : power θ k≤u^2 := by
  rw [power_order]
  have h1 : (0:ℝ)<n := by exact_mod_cast hn
  apply (div_le_iff₀ (by positivity : (0:ℝ)<(n:ℝ)^2)).mpr
  rw [← mul_pow]
  simpa only [Real.sq_sqrt (orderNormSq_nonneg _)] using
    pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

theorem box_of_fourth (hn : 0<n) (G : Graph n) {θ : Phase n} (h : IsLocalMinimum G θ)
    (hns : ¬ Synchronous θ) (hd : (6929/10000:ℝ)*n≤(minimumDegree G:ℝ)+1)
    (h4 : Real.sqrt (orderNormSq (fun x=>4*θ x))≤(3/5:ℝ)*n) : Box θ := by
  have h1 := (Transport.localMinimum_first_cap hn G hd h hns).le
  have h2 := Quadrupole.localMinimum_second_cap hn G h hns (6929/10000) (by norm_num) hd
  intro k
  unfold cap
  split
  · subst k
    have hh := power_of_sqrt_bound hn θ 1 (23/200) (by simpa using h1)
    norm_num [unitScale]
    linarith only [hh]
  split
  · subst k
    have hh := power_of_sqrt_bound hn θ 2 (3-4*(6929/10000)) (by simpa [secondNorm] using h2)
    norm_num [unitScale]
    linarith only [hh]
  split
  · subst k
    have hh := power_of_sqrt_bound hn θ 4 (3/5) (by simpa using h4)
    norm_num [unitScale]
    linarith only [hh]
  exact mul_le_of_le_one_right (by norm_num [unitScale]) (power_le_one hn G θ k)

theorem box_local (θ : Phase n) (hb : Box θ) (k : ℤ) :
    0≤pol true*(((unitScale*cap k:ℤ):ℝ)-scale*power θ k) := by
  have h := hb k
  simp only [pol,↓reduceIte,one_mul,Int.cast_mul]
  norm_num [unitScale,scale] at h ⊢
  linarith only [h]

theorem edge_count_lower (hn : 0<n) (G : Graph n) [DecidableRel G.Adj] (θ : Phase n)
    (hd : ∀i,(6929/10000:ℝ)*(n:ℝ)≤(G.degree i:ℝ)+1) :
    6929/10000≤moment G θ true 0 0 0 := by
  rw [moment_angular,angular_base hn _ (wt_symm G true)]
  simp only [Int.cast_zero,zero_mul,Real.cos_zero,mul_one]
  have hr (x : Fin n) := row_density hn G _ hd x
  have h0 := av_nonneg hr
  simpa only [wt,av_sub,mul_one,Bool.false_eq_true,↓reduceIte,av_const hn,sub_nonneg] using h0

end R60
end KuramotoCore.Round12.Quartic
end

#print axioms KuramotoCore.Round12.Quartic.R60.box_of_fourth
