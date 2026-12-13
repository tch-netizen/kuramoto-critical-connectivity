import S7AnalyticStationarity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

open scoped BigOperators

namespace KuramotoCore.S7Analytic

def offset (w : ℝ) : Fin 7→ℝ := ![-1,1,-w,w,-1,1,0]

theorem phase_hasDerivAt (w : ℝ) (i : Fin 7) :
    HasDerivAt (fun h => phase w h i) (offset w i) 0 := by
  have ha : HasDerivAt (fun h : ℝ => 2*Real.arctan (h/2)) 1 0 := by
    convert (((hasDerivAt_id (0:ℝ)).div_const 2).arctan).const_mul 2 using 1
    norm_num
  have hb : HasDerivAt (fun h : ℝ => 2*Real.arctan (w*h/2)) w 0 := by
    convert ((((hasDerivAt_id (0:ℝ)).const_mul w).div_const 2).arctan).const_mul 2 using 1
    norm_num
    ring
  fin_cases i <;> simp only [phase,offset,Matrix.cons_val_zero,Matrix.cons_val_succ]
  · exact ha.neg
  · exact ha
  · simpa using (hasDerivAt_const (0:ℝ) (Real.pi/2)).sub hb
  · simpa using (hasDerivAt_const (0:ℝ) (Real.pi/2)).add hb
  · simpa using (hasDerivAt_const (0:ℝ) Real.pi).sub ha
  · simpa using (hasDerivAt_const (0:ℝ) Real.pi).add ha
  · exact hasDerivAt_const (0:ℝ) (3*Real.pi/2)

theorem gain_hasDerivAt (q w : ℝ) (i j : Fin 7) :
    HasDerivAt (fun h => gain q w h i j)
      (mass q i*mass q j*cosine w 0 i j*(offset w i-offset w j)) 0 := by
  have hd := (((phase_hasDerivAt w i).sub (phase_hasDerivAt w j)).sin).const_mul (mass q i*mass q j)
  simpa only [phase_sin_sub,phase_cos_sub,mul_assoc,gain] using hd

theorem preliminary_hasDerivAt (q w : ℝ) (i j : Fin 7) :
    HasDerivAt (fun h => preliminary q w h i j) (slopeDensity q w i j) 0 := by
  simpa [preliminary] using (hasDerivAt_const (0:ℝ) (baseDensity q i j)).add
    ((hasDerivAt_id (0:ℝ)).mul_const (slopeDensity q w i j))

noncomputable def residualDerivative (q w : ℝ) (i : Fin 7) : ℝ :=
  ∑ j, (slopeDensity q w i j*gain q w 0 i j+
    baseDensity q i j*(mass q i*mass q j*cosine w 0 i j*(offset w i-offset w j)))

theorem residual_zero {q : ℝ} (hq : 0<q) (w : ℝ) (i : Fin 7) : residual q w 0 i=0 := by
  have hd : 7+q≠0 := by positivity
  fin_cases i <;>
    norm_num [residual,preliminary,baseDensity,gain,mass,sine,directionCos,directionSin,
      S7Physical.stereoCos,S7Physical.stereoSin,Fin.sum_univ_succ] <;> field_simp

set_option maxHeartbeats 2000000 in
theorem residualDerivative_zero {q : ℝ} (hq : 0<q) (w : ℝ) (i : Fin 7) :
    residualDerivative q w i=0 := by
  have hd : 7+q≠0 := by positivity
  have hd1 : 1+q≠0 := by positivity
  fin_cases i <;>
    norm_num [residualDerivative,baseDensity,slopeDensity,A1,A2,S7Corner.u13,gain,mass,sine,cosine,
      directionCos,directionSin,offset,S7Physical.stereoCos,S7Physical.stereoSin,Fin.sum_univ_succ]
    <;> field_simp <;> ring

theorem residual_hasDerivAt_zero {q : ℝ} (hq : 0<q) (w : ℝ) (i : Fin 7) :
    HasDerivAt (fun h => residual q w h i) 0 0 := by
  have hs := HasDerivAt.sum (u:=Finset.univ) (fun j (_ : j∈Finset.univ) =>
    (preliminary_hasDerivAt q w i j).mul (gain_hasDerivAt q w i j))
  have he : (∑ j, (slopeDensity q w i j*gain q w 0 i j+
      preliminary q w 0 i j*(mass q i*mass q j*cosine w 0 i j*(offset w i-offset w j))))=0 := by
    simpa [preliminary,residualDerivative] using residualDerivative_zero hq w i
  rw [he] at hs
  exact hs

end KuramotoCore.S7Analytic

#print axioms KuramotoCore.S7Analytic.residual_hasDerivAt_zero
