import FarGlobalTrial

noncomputable section
namespace KuramotoCore.Round12.Endpoint
open FarGlobal

def p : Data := ⟨0,1,3433/20000,3433/10000,-126/1000,0,0,0,0,0⟩

theorem valid : p.Valid := by norm_num [Data.Valid,p]

def P (c : ℝ) : ℝ := 7139/10000+6829/10000*c-305/10000*(2*c^2-1)
def Q (c : ℝ) : ℝ :=
  22114/100000+17628/100000*c-3818/100000*(2*c^2-1)+667/100000*(4*c^3-3*c)

def price (c D : ℝ) : ℝ :=
  (1-D*(2*c^2-1))*P c + (D-(2*c^2-1))*Q c

def gap0 (c : ℝ) : ℝ := P c+Q c

theorem piece0_0 (c : ℝ) (hl : (-1)≤c) (hh : c≤1) :
    0≤gap0 c := by
  have ha := sub_nonneg.mpr hl
  have hb := sub_nonneg.mpr hh
  rw [show gap0 c =
      (51/800000)*(c-(-1))^0*(1-c)^3 +
      (238939/800000)*(c-(-1))^1*(1-c)^2 +
      (78153/160000)*(c-(-1))^2*(1-c)^1 +
      (173221/800000)*(c-(-1))^3*(1-c)^0 by
    unfold gap0 P Q
    
    ring]
  positivity

theorem bound0 (c : ℝ) (hl : -1≤c) (hh : c≤1) : 0≤gap0 c := by
  exact piece0_0 c hl hh

def gap1 (c : ℝ) : ℝ := P c-Q c

theorem piece1_0 (c : ℝ) (hl : (-1)≤c) (hh : c≤1) :
    0≤gap1 c := by
  have ha := sub_nonneg.mpr hl
  have hb := sub_nonneg.mpr hh
  rw [show gap1 c =
      (49/800000)*(c-(-1))^0*(1-c)^3 +
      (83321/800000)*(c-(-1))^1*(1-c)^2 +
      (40931/160000)*(c-(-1))^2*(1-c)^1 +
      (100039/800000)*(c-(-1))^3*(1-c)^0 by
    unfold gap1 P Q
    
    ring]
  positivity

theorem bound1 (c : ℝ) (hl : -1≤c) (hh : c≤1) : 0≤gap1 c := by
  exact piece1_0 c hl hh

def gap2 (c : ℝ) : ℝ := (1+c)*(P c+Q c-1)-p.T*c*(2+c)+4*p.T*p.b*c*(1+c)-4*p.T*p.b^2*c*(1+c)^2

theorem piece2_0 (c : ℝ) (hl : (-1)≤c) (hh : c≤0) :
    0≤gap2 c := by
  have ha := sub_nonneg.mpr hl
  have hb := sub_nonneg.mpr hh
  rw [show gap2 c =
      (3433/10000)*(c-(-1))^0*(0-c)^4 +
      (1366833/2500000)*(c-(-1))^1*(0-c)^3 +
      (174879577/625000000)*(c-(-1))^2*(0-c)^2 +
      (33383827/625000000)*(c-(-1))^3*(0-c)^1 +
      (93/25000)*(c-(-1))^4*(0-c)^0 by
    unfold gap2 P Q
    unfold p
    ring]
  positivity

theorem piece2_1 (c : ℝ) (hl : 0≤c) (hh : c≤(1/4)) :
    0≤gap2 c := by
  have ha := sub_nonneg.mpr hl
  have hb := sub_nonneg.mpr hh
  rw [show gap2 c =
      (2976/3125)*(c-0)^0*((1/4)-c)^4 +
      (13116173/9765625)*(c-0)^1*((1/4)-c)^3 +
      (5718043/9765625)*(c-0)^2*((1/4)-c)^2 +
      (13160099/31250000)*(c-0)^3*((1/4)-c)^1 +
      (1581573/6250000)*(c-0)^4*((1/4)-c)^0 by
    unfold gap2 P Q
    unfold p
    ring]
  positivity

theorem piece2_2 (c : ℝ) (hl : (1/4)≤c) (hh : c≤(1/2)) :
    0≤gap2 c := by
  have ha := sub_nonneg.mpr hl
  have hb := sub_nonneg.mpr hh
  rw [show gap2 c =
      (1581573/6250000)*(c-(1/4))^0*((1/2)-c)^4 +
      (50102821/31250000)*(c-(1/4))^1*((1/2)-c)^3 +
      (322814759/78125000)*(c-(1/4))^2*((1/2)-c)^2 +
      (157937111/39062500)*(c-(1/4))^3*((1/2)-c)^1 +
      (25157807/19531250)*(c-(1/4))^4*((1/2)-c)^0 by
    unfold gap2 P Q
    unfold p
    ring]
  positivity

theorem piece2_3 (c : ℝ) (hl : (1/2)≤c) (hh : c≤1) :
    0≤gap2 c := by
  have ha := sub_nonneg.mpr hl
  have hb := sub_nonneg.mpr hh
  rw [show gap2 c =
      (25157807/312500000)*(c-(1/2))^0*(1-c)^4 +
      (143956573/312500000)*(c-(1/2))^1*(1-c)^3 +
      (129951169/156250000)*(c-(1/2))^2*(1-c)^2 +
      (17389451/39062500)*(c-(1/2))^3*(1-c)^1 +
      (198423/9765625)*(c-(1/2))^4*(1-c)^0 by
    unfold gap2 P Q
    unfold p
    ring]
  positivity

theorem bound2 (c : ℝ) (hl : -1≤c) (hh : c≤1) : 0≤gap2 c := by
  rcases le_total c (0:ℝ) with ha | hl
  · exact piece2_0 c hl ha
  rcases le_total c ((1/4):ℝ) with ha | hl
  · exact piece2_1 c hl ha
  rcases le_total c ((1/2):ℝ) with ha | hl
  · exact piece2_2 c hl ha
  exact piece2_3 c hl hh

def gap3 (c : ℝ) : ℝ := P c-Q c-1-p.T*(1-c)*(4*p.b-1+4*p.b^2*c)

theorem piece3_0 (c : ℝ) (hl : (-1)≤c) (hh : c≤0) :
    0≤gap3 c := by
  have ha := sub_nonneg.mpr hl
  have hb := sub_nonneg.mpr hh
  rw [show gap3 c =
      (11990351/156250000)*(c-(-1))^0*(0-c)^3 +
      (40224231/625000000)*(c-(-1))^1*(0-c)^2 +
      (9814827/625000000)*(c-(-1))^2*(0-c)^1 +
      (877/625000)*(c-(-1))^3*(0-c)^0 by
    unfold gap3 P Q
    unfold p
    ring]
  positivity

theorem piece3_1 (c : ℝ) (hl : 0≤c) (hh : c≤(1/4)) :
    0≤gap3 c := by
  have ha := sub_nonneg.mpr hl
  have hb := sub_nonneg.mpr hh
  rw [show gap3 c =
      (7016/78125)*(c-0)^0*((1/4)-c)^3 +
      (3340173/39062500)*(c-0)^1*((1/4)-c)^2 +
      (7850961/156250000)*(c-0)^2*((1/4)-c)^1 +
      (4353519/156250000)*(c-0)^3*((1/4)-c)^0 by
    unfold gap3 P Q
    unfold p
    ring]
  positivity

theorem piece3_2 (c : ℝ) (hl : (1/4)≤c) (hh : c≤(1/2)) :
    0≤gap3 c := by
  have ha := sub_nonneg.mpr hl
  have hb := sub_nonneg.mpr hh
  rw [show gap3 c =
      (4353519/156250000)*(c-(1/4))^0*((1/2)-c)^3 +
      (18270153/156250000)*(c-(1/4))^1*((1/2)-c)^2 +
      (8549769/39062500)*(c-(1/4))^2*((1/2)-c)^1 +
      (4028423/39062500)*(c-(1/4))^3*((1/2)-c)^0 by
    unfold gap3 P Q
    unfold p
    ring]
  positivity

theorem piece3_3 (c : ℝ) (hl : (1/2)≤c) (hh : c≤1) :
    0≤gap3 c := by
  have ha := sub_nonneg.mpr hl
  have hb := sub_nonneg.mpr hh
  rw [show gap3 c =
      (4028423/312500000)*(c-(1/2))^0*(1-c)^3 +
      (19156269/312500000)*(c-(1/2))^1*(1-c)^2 +
      (12220173/156250000)*(c-(1/2))^2*(1-c)^1 +
      (39/12500)*(c-(1/2))^3*(1-c)^0 by
    unfold gap3 P Q
    unfold p
    ring]
  positivity

theorem bound3 (c : ℝ) (hl : -1≤c) (hh : c≤1) : 0≤gap3 c := by
  rcases le_total c (0:ℝ) with ha | hl
  · exact piece3_0 c hl ha
  rcases le_total c ((1/4):ℝ) with ha | hl
  · exact piece3_1 c hl ha
  rcases le_total c ((1/2):ℝ) with ha | hl
  · exact piece3_2 c hl ha
  exact piece3_3 c hl hh

theorem clip_le_price (c D : ℝ) (hl : -1≤c) (hh : c≤1) (dl : -1≤D) (dh : D≤1) :
    p.clip c D ≤ price c D := by
  have hp : 0≤1+c := by linarith only [hl]
  have hm : 0≤1-c := by linarith only [hh]
  have ha : 0≤(1+D)/2 := by linarith only [dl]
  have hb : 0≤(1-D)/2 := by linarith only [dh]
  have e : price c D = (1+D)/2*(2*(1-c)*(1+c)*gap0 c) +
      (1-D)/2*(2*c^2*gap1 c) := by unfold price gap0 gap1; ring
  have f : price c D-p.K c D = (1+D)/2*(2*(1-c)*gap2 c) +
      (1-D)/2*(2*c^2*gap3 c) := by
    unfold price Data.K gap2 gap3 p
    ring
  apply max_le
  · apply sub_nonneg.mp
    rw [f]
    have h₂ := bound2 c hl hh
    have h₃ := bound3 c hl hh
    positivity
  · rw [e]
    have h₀ := bound0 c hl hh
    have h₁ := bound1 c hl hh
    positivity

end KuramotoCore.Round12.Endpoint
end

#print axioms KuramotoCore.Round12.Endpoint.clip_le_price
