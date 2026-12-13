import PhysicalDualEnvelope

noncomputable section

namespace KuramotoCore.Round12.Transport

/-- Half the physical edge kernel. Its coordinates are the cosine of the
phase difference and the mean of the two endpoint cosines. -/
def K (c z : ℝ) : ℝ :=
  1 - 46677/100000*z - 44533/100000*2*z*(1-c) +
    c*(63879/100000*(1-c) + 12951/100000*(1-(2*c^2-1)) -
      4*(28746/100000)*z*(1-c))

/-- The odd Chebyshev terms interpolate linearly in the mean cosine. -/
def Q (c z : ℝ) : ℝ :=
  75040/100000 - 91210/100000*z + 74742/100000*c -
    (14818/100000*c + 24990/100000*(2*c^2-1) + 9949/100000*(4*c^3-3*c) -
      2*(7885/100000)*z*(2*c-1) - 2*(14382/100000)*z*(4*c^2-2*c-1))

theorem Q_end (x : ℝ) (hx : x^2 ≤ 1) :
    0 ≤ Q (2*x^2-1) x := by
  have hs : 0 ≤ 1 - x^2 := sub_nonneg.mpr hx
  rw [show Q (2*x^2-1) x =
    (
    (27333/100000000) * (1 + (77134/3037) * x + (-918901/27333) * x^2 + (-203426/9111) * x^3)^2 +
    (50398171869/303700000000) * (x + (-65688246353/50398171869) * x^2 + (-14897065367/16799390623) * x^3)^2 +
    (393149519220129977/3779862890175000000) * (x^2 + (-686087403176423202/393149519220129977) * x^3)^2 +
    (3216896080616797363523/1572598076880519908000000) * (x^3)^2) +
    (1 - x^2) * (
    (47667/100000000) * (1 + (1955794/47667) * x + (-3543067/47667) * x^2)^2 +
    (838568567011/2383350000000) * (x + (-3012219545561/1677137134022) * x^2)^2 +
    (119308381882681011/167713713402200000000) * (x^2)^2) by
       unfold Q
       ring]
  positivity

theorem Q_sub_K_end (x : ℝ) (hx : x^2 ≤ 1) :
    0 ≤ Q (2*x^2-1) x - K (2*x^2-1) x := by
  have hs : 0 ≤ 1 - x^2 := sub_nonneg.mpr hx
  rw [show Q (2*x^2-1) x - K (2*x^2-1) x =
    (
    (12113/50000000) * (1 + (-1031/24226) * x + (-9318/12113) * x^2 + (310/12113) * x^3)^2 +
    (870176677/2422600000000) * (x + (-6713100/870176677) * x^2 + (-737720808/870176677) * x^3)^2 +
    (9752073713373/87017667700000000) * (x^2 + (554316098255/9752073713373) * x^3)^2 +
    (113373413869726601/975207371337300000000) * (x^3)^2) +
    (1 - x^2) * (
    (13904387/50000000) * (1 + (71531/27808774) * x + (-27797974/13904387) * x^2)^2 +
    (121218471957/556175480000000) * (x + (-5548411294/202030786595) * x^2)^2 +
    (1029467676561571/2525384832437500000) * (x^2)^2) by
       unfold Q K
       ring]
  positivity

theorem interpolate_nonneg (a b u : ℝ) (hu : -1 ≤ u) (hv : u ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ (a*(1+u)+b*(1-u))/2 := by
  have hp : 0 ≤ 1+u := by linarith only [hu]
  have hm : 0 ≤ 1-u := sub_nonneg.mpr hv
  positivity

theorem Q_cover (x u : ℝ) (hx : x^2 ≤ 1) (hu : -1 ≤ u) (hv : u ≤ 1) :
    0 ≤ Q (2*x^2-1) (x*u) ∧ K (2*x^2-1) (x*u) ≤ Q (2*x^2-1) (x*u) := by
  have hh : (-x)^2 ≤ 1 := by simpa only [neg_sq] using hx
  constructor
  · rw [show Q (2*x^2-1) (x*u) =
        (Q (2*x^2-1) x*(1+u)+Q (2*(-x)^2-1) (-x)*(1-u))/2 by unfold Q; ring]
    exact interpolate_nonneg _ _ u hu hv (Q_end x hx) (Q_end (-x) hh)
  · rw [← sub_nonneg,show Q (2*x^2-1) (x*u)-K (2*x^2-1) (x*u) =
        ((Q (2*x^2-1) x - K (2*x^2-1) x)*(1+u) +
          (Q (2*(-x)^2-1) (-x) - K (2*(-x)^2-1) (-x))*(1-u))/2 by unfold Q K; ring]
    exact interpolate_nonneg _ _ u hu hv (Q_sub_K_end x hx) (Q_sub_K_end (-x) hh)

def meanCos (x y : ℝ) : ℝ := (Real.cos x+Real.cos y)/2

theorem meanCos_half (x y : ℝ) :
    meanCos x y = Real.cos ((x-y)/2)*Real.cos ((x+y)/2) := by
  have e := Real.cos_add ((x-y)/2) ((x+y)/2)
  have f := Real.cos_sub ((x-y)/2) ((x+y)/2)
  rw [show (x-y)/2+(x+y)/2=x by ring] at e
  rw [show (x-y)/2-(x+y)/2= -y by ring, Real.cos_neg] at f
  unfold meanCos
  linarith only [e,f]

theorem Q_physical (x y : ℝ) :
    0 ≤ Q (Real.cos (x-y)) (meanCos x y) ∧
    K (Real.cos (x-y)) (meanCos x y) ≤ Q (Real.cos (x-y)) (meanCos x y) := by
  have h := Real.cos_two_mul ((x-y)/2)
  rw [show 2*((x-y)/2)=x-y by ring] at h
  rw [h,meanCos_half]
  apply Q_cover
  · nlinarith only [Real.sin_sq_add_cos_sq ((x-y)/2),sq_nonneg (Real.sin ((x-y)/2))]
  · exact Real.neg_one_le_cos _
  · exact Real.cos_le_one _

end KuramotoCore.Round12.Transport

end

#print axioms KuramotoCore.Round12.Transport.Q_physical
