import FarGlobalKernel

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.FarGlobal

open PhysicalDual

theorem mix_cross (x y : ℝ) :
    (Real.cos x-Real.cos y)*(Real.cos (3*x)-Real.cos (3*y)) -
    (Real.sin x-Real.sin y)*(Real.sin (3*x)-Real.sin (3*y)) =
    -2*Real.cos (2*(x+y))*(1-Real.cos (x-y))*(1+2*Real.cos (x-y)) := by
  have h₁ := Real.cos_add_cos (4*x) (4*y)
  have h₂ := Real.cos_add_cos (3*x+y) (3*y+x)
  rw [show (4*x+4*y)/2=2*(x+y) by ring,
    show (4*x-4*y)/2=2*(x-y) by ring,Real.cos_two_mul (x-y)] at h₁
  rw [show (3*x+y+(3*y+x))/2=2*(x+y) by ring,
    show (3*x+y-(3*y+x))/2=x-y by ring] at h₂
  calc
    _ = Real.cos (4*x)+Real.cos (4*y)-(Real.cos (3*x+y)+Real.cos (3*y+x)) := by
      rw [show 4*x=3*x+x by ring,show 4*y=3*y+y by ring]
      simp only [Real.cos_add]
      ring
    _ = _ := by rw [h₁,h₂]; ring

namespace Data

def trialX (p : Data) (x : ℝ) : ℝ :=
  Real.sqrt p.T*((1-p.b)*Real.cos x+p.b*Real.cos (3*x))

def trialY (p : Data) (x : ℝ) : ℝ :=
  Real.sqrt p.T*((1-p.b)*Real.sin x-p.b*Real.sin (3*x))

theorem trial_pair (p : Data) (hp : p.Valid) (x y : ℝ) :
    (p.trialX x-p.trialX y)^2+(p.trialY x-p.trialY y)^2 =
    2*p.T*(1-Real.cos (x-y))*((1-p.b)^2+p.b^2*(1+2*Real.cos (x-y))^2-
      2*p.b*(1-p.b)*(1+2*Real.cos (x-y))*Real.cos (2*(x+y))) := by
  have hF := hp.2.2.1
  have hT := hp.2.2.2.1
  have ht : 0≤p.T := by linarith only [hF,hT]
  have hh := first_harmonic_distance (3*x) (3*y)
  rw [show 3*x-3*y=3*(x-y) by ring,Real.cos_three_mul (x-y)] at hh
  calc
    _ = (Real.sqrt p.T)^2*((1-p.b)^2*
          ((Real.cos x-Real.cos y)^2+(Real.sin x-Real.sin y)^2)+
        p.b^2*((Real.cos (3*x)-Real.cos (3*y))^2+(Real.sin (3*x)-Real.sin (3*y))^2)+
        2*p.b*(1-p.b)*((Real.cos x-Real.cos y)*(Real.cos (3*x)-Real.cos (3*y)) -
          (Real.sin x-Real.sin y)*(Real.sin (3*x)-Real.sin (3*y)))) := by
      unfold trialX trialY
      ring
    _ = _ := by
      rw [Real.sq_sqrt ht,first_harmonic_distance,hh,mix_cross]
      ring

theorem Dz (x y : ℝ) :
    Real.cos (2*(x+y))*(2*(Real.cos (x-y))^2-1) =
      (Real.cos (4*x)+Real.cos (4*y))/2 := by
  have h := Real.cos_add_cos (4*x) (4*y)
  rw [show (4*x+4*y)/2=2*(x+y) by ring,
    show (4*x-4*y)/2=2*(x-y) by ring,Real.cos_two_mul (x-y)] at h
  nlinarith only [h]

theorem trial_kernel (p : Data) (hp : p.Valid) (x y : ℝ) :
    p.weight x+p.weight y+
    (p.F*Real.sin (4*x)-p.F*Real.sin (4*y))*Real.sin (x-y)+
    Real.cos (x-y)*((p.trialX x-p.trialX y)^2+(p.trialY x-p.trialY y)^2) =
    p.K (Real.cos (x-y)) (Real.cos (2*(x+y))) := by
  rw [p.trial_pair hp]
  unfold weight K
  rw [Dz]
  linear_combination 2*p.F * fourth_torque_pair x y

def shiftedClip (p : Data) (α x y : ℝ) : ℝ :=
  p.clip (Real.cos (x-y)) (Real.cos (2*((x-α)+(y-α))))

theorem physical_clip {n : ℕ} (p : Data) (hp : p.Valid) (G : Graph n)
    [DecidableRel G.Adj] {θ : Phase n} (h : IsLocalMinimum G θ)
    (α d : ℝ) (hd : ∀ i,d≤(G.degree i:ℝ)+1) :
    2*d*(∑ i,p.weight (θ i-α)) ≤ ∑ i,∑ j,p.shiftedClip α (θ i) (θ j) := by
  let a : Phase n := fun i => p.weight (θ i-α)
  let f : Phase n := fun i => p.F*Real.sin (4*(θ i-α))
  let v : Fin 2 → Phase n := ![fun i => p.trialX (θ i-α),fun i => p.trialY (θ i-α)]
  have ha (i : Fin n) : 0≤a i := by
    have h₀ := hp.1
    have h₁ := hp.2.1
    have h₂ := sub_nonneg.mpr (Real.cos_le_one (4*(θ i-α)))
    unfold a weight
    positivity
  have hh := localMinimum_clipped_kernel G h a f v d ha hd
  have he (i j : Fin n) : kernel θ a f v i j =
      p.K (Real.cos (θ i-θ j)) (Real.cos (2*((θ i-α)+(θ j-α)))) := by
    unfold kernel
    rw [Fin.sum_univ_two]
    change p.weight (θ i-α)+p.weight (θ j-α)+
      (p.F*Real.sin (4*(θ i-α))-p.F*Real.sin (4*(θ j-α)))*Real.sin (θ i-θ j)+
      (Real.cos (θ i-θ j)*(p.trialX (θ i-α)-p.trialX (θ j-α))^2+
       Real.cos (θ i-θ j)*(p.trialY (θ i-α)-p.trialY (θ j-α))^2)=_
    rw [← mul_add (Real.cos (θ i-θ j))]
    have hv := p.trial_kernel hp (θ i-α) (θ j-α)
    rw [show θ i-α-(θ j-α)=θ i-θ j by ring] at hv
    exact hv
  simp_rw [he] at hh
  exact hh

end Data
end KuramotoCore.Round12.FarGlobal

end

#print axioms KuramotoCore.Round12.FarGlobal.Data.physical_clip
