import S7AnalyticStationarity

namespace KuramotoCore.S7Analytic

def neighborCode : Fin 7→Fin 7→ℕ :=
  ![![0,0,1,1,0,0,1],![0,0,1,1,0,0,1],![1,1,0,0,1,1,0],
    ![1,1,0,0,1,1,0],![0,0,1,1,0,0,1],![0,0,1,1,0,0,1],![1,1,0,0,1,1,0]]

noncomputable def sinSlopeA (h : ℝ) : ℝ := 1/(1+(h/2)^2)
noncomputable def sinSlopeB (w h : ℝ) : ℝ := w/(1+(w*h/2)^2)
noncomputable def scaledD (w h : ℝ) : ℝ :=
  S7Physical.stereoCos (h/2)*sinSlopeB w h-sinSlopeA h*S7Physical.stereoCos (w*h/2)
noncomputable def scaledE (w h : ℝ) : ℝ :=
  S7Physical.stereoCos (h/2)*sinSlopeB w h+sinSlopeA h*S7Physical.stereoCos (w*h/2)

noncomputable def scaledCosine (w h : ℝ) : Fin 7→Fin 7→ℝ :=
  let d := scaledD w h
  let e := scaledE w h
  let a := sinSlopeA h
  ![![0,0,d,-e,0,0,a],![0,0,e,-d,0,0,-a],![d,e,0,0,-d,-e,0],
    ![-e,-d,0,0,e,d,0],![0,0,-d,e,0,0,-a],![0,0,-e,d,0,0,a],![a,-a,0,0,-a,a,0]]

theorem stereoSin_A (h : ℝ) : S7Physical.stereoSin (h/2)=h*sinSlopeA h := by
  unfold S7Physical.stereoSin sinSlopeA
  ring

theorem stereoSin_B (w h : ℝ) : S7Physical.stereoSin (w*h/2)=h*sinSlopeB w h := by
  unfold S7Physical.stereoSin sinSlopeB
  ring

theorem cosine_eq_scaled (w h : ℝ) (i j : Fin 7) (hn : neighborCode i j=1) :
    cosine w h i j=h*scaledCosine w h i j := by
  have ha := stereoSin_A h
  have hb := stereoSin_B w h
  fin_cases i <;> fin_cases j <;> simp [neighborCode] at hn
  all_goals simp [cosine,directionCos,directionSin,scaledCosine,scaledD,scaledE,ha,hb]
  all_goals ring

theorem sinSlopeA_continuous : Continuous sinSlopeA := by
  unfold sinSlopeA
  exact continuous_const.div (continuous_const.add ((continuous_id.div_const 2).pow 2))
    (fun h => by positivity)

theorem sinSlopeB_continuous (w : ℝ) : Continuous (sinSlopeB w) := by
  unfold sinSlopeB
  exact continuous_const.div (continuous_const.add (((continuous_const.mul continuous_id).div_const 2).pow 2))
    (fun h => by positivity)

theorem stereoCos_continuous : Continuous S7Physical.stereoCos := by
  unfold S7Physical.stereoCos
  exact (continuous_const.sub (continuous_id.pow 2)).div (continuous_const.add (continuous_id.pow 2))
    (fun h => by positivity)

theorem scaledCosine_continuous (w : ℝ) (i j : Fin 7) :
    Continuous (fun h => scaledCosine w h i j) := by
  have ha := sinSlopeA_continuous
  have hb := sinSlopeB_continuous w
  have hca : Continuous (fun h : ℝ => S7Physical.stereoCos (h/2)) :=
    stereoCos_continuous.comp (continuous_id.div_const 2)
  have hcb : Continuous (fun h : ℝ => S7Physical.stereoCos (w*h/2)) :=
    stereoCos_continuous.comp ((continuous_const.mul continuous_id).div_const 2)
  have hd : Continuous (scaledD w) := (hca.mul hb).sub (ha.mul hcb)
  have he : Continuous (scaledE w) := (hca.mul hb).add (ha.mul hcb)
  fin_cases i <;> fin_cases j <;> simp only [scaledCosine,Matrix.cons_val_zero,Matrix.cons_val_succ]
  all_goals first | exact continuous_const | exact ha | exact ha.neg | exact hd | exact hd.neg | exact he | exact he.neg

end KuramotoCore.S7Analytic

#print axioms KuramotoCore.S7Analytic.cosine_eq_scaled
#print axioms KuramotoCore.S7Analytic.scaledCosine_continuous
