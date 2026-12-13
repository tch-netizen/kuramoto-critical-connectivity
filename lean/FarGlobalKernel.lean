import FourthHarmonicKernel

open scoped BigOperators

noncomputable section

namespace KuramotoCore.Round12.FarGlobal

/-- Coefficients for the physical trial and the majorant of the quarter-orbit average. -/
structure Data where
  a₀ : ℝ
  a₁ : ℝ
  F : ℝ
  T : ℝ
  b : ℝ
  g₀ : ℝ
  g₁ : ℝ
  h₄ : ℝ
  h₈ : ℝ
  h₁₂ : ℝ

namespace Data

def weight (p : Data) (x : ℝ) : ℝ :=
  (p.a₀ + p.a₁ * (1 - Real.cos (4*x))) / 2

def K (p : Data) (c D : ℝ) : ℝ :=
  p.a₀+p.a₁*(1-D*(2*c^2-1))+4*p.F*c*(1-c^2)*D+
    2*p.T*c*(1-c)*((1-p.b)^2+p.b^2*(1+2*c)^2-2*p.b*(1-p.b)*(1+2*c)*D)

def M (p : Data) (c D : ℝ) : ℝ :=
  let z := 2*c^2-1
  let U := 2*z^2-1
  p.g₀+p.g₁*D*z+p.h₄*U-p.h₈*(2*U^2-1)-p.h₁₂*(4*U^3-3*U)

def clip (p : Data) (c D : ℝ) : ℝ := max (p.K c D) 0

def orbit (p : Data) (c s D : ℝ) : ℝ :=
  (p.clip c D+p.clip (-c) D+p.clip s (-D)+p.clip (-s) (-D))/4

def Mask (p : Data) (c s i j : ℝ) : Prop :=
  p.K c 1 + p.K s (-1) + i*p.K (-c) 1 + j*p.K (-s) (-1) ≤ 4*p.M c 1

def Valid (p : Data) : Prop :=
  0≤p.a₀ ∧ 0<p.a₁ ∧ 0≤p.F ∧ 2*p.F≤p.T ∧ p.b≤0 ∧
  2*p.F*(1-4*p.b)≤p.a₁ ∧ 0≤p.h₄ ∧ 0≤p.h₈ ∧ 0≤p.h₁₂

def Covers (p : Data) (R : ℝ) : Prop :=
  p.g₀+p.g₁*R+p.h₄*R^2 ≤ 433/625*(p.a₀+p.a₁*(1-R))

def Masks (p : Data) : Prop := ∀ t : ℝ, 0≤t → t≤1 →
  let c := (1-t^2)/(1+t^2)
  let s := 2*t/(1+t^2)
  p.Mask c s 0 0 ∧ p.Mask c s 0 1 ∧ p.Mask c s 1 0 ∧ p.Mask c s 1 1

theorem covers_between (p : Data) (hp : p.Valid) {l r R : ℝ}
    (h₁ : p.Covers l) (h₂ : p.Covers r) (hl : l≤R) (hr : R≤r) :
    p.Covers R := by
  unfold Covers at *
  rcases hl.eq_or_lt with e | hl
  · exact e ▸ h₁
  have hh := mul_nonneg hp.2.2.2.2.2.2.1
    (mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hl.le))
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (hl.trans_le hr))
  nlinarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hr),
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hl.le),
    mul_nonneg (sub_nonneg.mpr (hl.le.trans hr)) hh]

theorem K_pos (p : Data) (hp : p.Valid) {c : ℝ} (h : 0≤c) (h' : c≤1) :
    0≤p.K c 1 := by
  obtain ⟨ha,hb,hf,ht,_,_,_,_,_⟩ := hp
  have hT : 0≤p.T := by linarith only [hf,ht]
  have hs : 0≤1-c^2 := by nlinarith only [mul_nonneg h (sub_nonneg.mpr h'),h']
  have hh : 0≤1-c := sub_nonneg.mpr h'
  rw [show p.K c 1 = p.a₀+2*p.a₁*(1-c^2)+4*p.F*c*(1-c^2)+
    2*p.T*c*(1-c)*((1-p.b)-p.b*(1+2*c))^2 by unfold K; ring]
  positivity

theorem K_neg (p : Data) (hp : p.Valid) {s : ℝ} (h : 0≤s) (h' : s≤1) :
    0≤p.K s (-1) := by
  obtain ⟨ha,_,hf,ht,hb,hu,_,_,_⟩ := hp
  have hs : 0≤1-s := sub_nonneg.mpr h'
  have hT := sub_nonneg.mpr ht
  have he := sub_nonneg.mpr hu
  have hb' : 0≤1-4*p.b := by linarith only [hb]
  rw [show p.K s (-1) = p.a₀+2*(p.a₁-2*p.F*(1-4*p.b))*s^2+
    4*p.F*(1-4*p.b)*s^3+16*p.F*(1-s)*s^3*p.b^2+
    2*(p.T-2*p.F)*s*(1-s)*(1+2*p.b*s)^2 by unfold K; ring]
  positivity

theorem orbit_endpoint (p : Data) (hp : p.Valid) (hm : p.Masks)
    {c s : ℝ} (h : 0≤c) (k : 0≤s) (hc : c^2+s^2=1) :
    p.orbit c s 1 ≤ p.M c 1 := by
  have hu : c≤1 := by nlinarith only [hc,sq_nonneg s,sq_nonneg (c-1)]
  have hv : s≤1 := by nlinarith only [hc,sq_nonneg c,sq_nonneg (s-1)]
  let t := s/(1+c)
  have hp' : 0 < 1+c := by positivity
  have ht : 0≤t := by unfold t; positivity
  have ht' : t≤1 := by unfold t; rw [div_le_iff₀ hp']; linarith only [h,hv]
  have hw : 0 < 1+t^2 := by positivity
  have hx : 1+t^2 = 2/(1+c) := by
    unfold t
    field_simp
    nlinarith only [hc]
  have hy : (1-t^2)/(1+t^2)=c := by
    rw [div_eq_iff hw.ne',hx]
    unfold t
    field_simp
    nlinarith only [hc]
  have hz : 2*t/(1+t^2)=s := by
    rw [div_eq_iff hw.ne',hx]
    unfold t
    ring
  have H := hm t ht ht'
  dsimp only at H
  rw [hy,hz] at H
  unfold Mask at H
  obtain ⟨h00,h01,h10,h11⟩ := H
  unfold orbit clip
  rw [max_eq_left (p.K_pos hp h hu),max_eq_left (p.K_neg hp k hv)]
  rcases le_total (p.K (-c) 1) 0 with e | e <;>
    rcases le_total (p.K (-s) (-1)) 0 with f | f <;>
    simp only [max_eq_left, max_eq_right, e, f] <;>
    linarith only [h00,h01,h10,h11]

end Data

end KuramotoCore.Round12.FarGlobal

end

#print axioms KuramotoCore.Round12.FarGlobal.Data.orbit_endpoint
