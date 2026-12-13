import S7AnalyticDefs

open scoped BigOperators

namespace KuramotoCore.S7Rational

def stereoCos (t : ℚ) : ℚ := (1-t^2)/(1+t^2)
def stereoSin (t : ℚ) : ℚ := 2*t/(1+t^2)
def u13 (q w : ℚ) : ℚ := (2*q^2*w^2+2*q^2*w-q^2-6*q+4*w^2-2*w+3)/2

def flow (r : Fin 7→ℚ) : Fin 6→ℚ :=
  ![-r 0,-r 0-r 2,-r 0-r 2-r 4,-r 0-r 2-r 4-r 6,
    -r 0-r 2-r 4-r 6-r 5,-r 0-r 2-r 4-r 6-r 5-r 3]

noncomputable def edgeCorrection (r : Fin 7→ℚ) (W : Fin 7→Fin 7→ℚ) : Fin 6→ℚ :=
  ![flow r 0/W 0 2,flow r 1/W 2 4,flow r 2/W 4 6,
    flow r 3/W 6 5,flow r 4/W 5 3,flow r 5/W 3 1]

def correction (d : Fin 6→ℚ) : Fin 7→Fin 7→ℚ :=
  ![![0,0,d 0,0,0,0,0], ![0,0,0,d 5,0,0,0],
    ![d 0,0,0,0,d 1,0,0], ![0,d 5,0,0,0,d 4,0],
    ![0,0,d 1,0,0,0,d 2], ![0,0,0,d 4,0,0,d 3],
    ![0,0,0,0,d 2,d 3,0]]

noncomputable def mass (q : ℚ) : Fin 7→ℚ :=
  ![1/(7+q),1/(7+q),1/(7+q),1/(7+q),1/(7+q),1/(7+q),(1+q)/(7+q)]

noncomputable def directionCos (w h : ℚ) : Fin 7→ℚ :=
  ![stereoCos (h/2),stereoCos (h/2),
    stereoSin (w*h/2),-stereoSin (w*h/2),
    -stereoCos (h/2),-stereoCos (h/2),0]

noncomputable def directionSin (w h : ℚ) : Fin 7→ℚ :=
  ![-stereoSin (h/2),stereoSin (h/2),
    stereoCos (w*h/2),stereoCos (w*h/2),
    stereoSin (h/2),-stereoSin (h/2),-1]

noncomputable def cosine (w h : ℚ) (i j : Fin 7) : ℚ :=
  directionCos w h i*directionCos w h j+directionSin w h i*directionSin w h j
noncomputable def sine (w h : ℚ) (i j : Fin 7) : ℚ :=
  directionSin w h i*directionCos w h j-directionCos w h i*directionSin w h j

def baseDensity (q : ℚ) : Fin 7→Fin 7→ℚ :=
  ![![1,1,1,q,0,0,1],![1,1,q,1,0,0,1],![1,q,1,1,1,q,0],
    ![q,1,1,1,q,1,0],![0,0,1,q,1,1,1],![0,0,q,1,1,1,1],![1,1,0,0,1,1,1]]

noncomputable def A1 (q w : ℚ) : ℚ := w*(w+1)-u13 q w/2
noncomputable def A2 (q w : ℚ) : ℚ := u13 q w/2-w*(w-1)

noncomputable def slopeDensity (q w : ℚ) : Fin 7→Fin 7→ℚ :=
  let k : ℚ := 19/10
  let a := A1 q w-k
  let b := A2 q w-k
  let c := (A1 q w+2-2*k)/(1+q)
  let d := (A2 q w-2-2*k)/(1+q)
  ![![0,0,a,-k,0,0,c],![0,0,b,-k,0,0,d],![a,b,0,0,-k,-k,0],
    ![-k,-k,0,0,b,a,0],![0,0,-k,b,0,0,d],![0,0,-k,a,0,0,c],![c,d,0,0,d,c,0]]

noncomputable def preliminary (q w h : ℚ) (i j : Fin 7) : ℚ :=
  baseDensity q i j+h*slopeDensity q w i j
noncomputable def gain (q w h : ℚ) (i j : Fin 7) : ℚ := mass q i*mass q j*sine w h i j
noncomputable def residual (q w h : ℚ) (i : Fin 7) : ℚ :=
  ∑ j, preliminary q w h i j*gain q w h i j
noncomputable def density (q w h : ℚ) (i j : Fin 7) : ℚ := preliminary q w h i j+
  correction (edgeCorrection (residual q w h) (gain q w h)) i j


theorem cast_stereoCos (t : ℚ) : (stereoCos t : ℝ)=S7Physical.stereoCos t := by
  simp [stereoCos,S7Physical.stereoCos]
theorem cast_stereoSin (t : ℚ) : (stereoSin t : ℝ)=S7Physical.stereoSin t := by
  simp [stereoSin,S7Physical.stereoSin]
theorem cast_u13 (q w : ℚ) : (u13 q w : ℝ)=S7Corner.u13 q w := by
  simp [u13,S7Corner.u13]

theorem cast_mass (q : ℚ) (i : Fin 7) : (mass q i : ℝ)=S7Analytic.mass q i := by
  fin_cases i <;> simp [mass,S7Analytic.mass]
theorem cast_directionCos (w h : ℚ) (i : Fin 7) :
    (directionCos w h i : ℝ)=S7Analytic.directionCos w h i := by
  fin_cases i <;> simp [directionCos,S7Analytic.directionCos,cast_stereoCos,cast_stereoSin]
theorem cast_directionSin (w h : ℚ) (i : Fin 7) :
    (directionSin w h i : ℝ)=S7Analytic.directionSin w h i := by
  fin_cases i <;> simp [directionSin,S7Analytic.directionSin,cast_stereoCos,cast_stereoSin]
theorem cast_sine (w h : ℚ) (i j : Fin 7) : (sine w h i j : ℝ)=S7Analytic.sine w h i j := by
  simp [sine,S7Analytic.sine,cast_directionCos,cast_directionSin]
theorem cast_baseDensity (q : ℚ) (i j : Fin 7) :
    (baseDensity q i j : ℝ)=S7Analytic.baseDensity q i j := by
  fin_cases i <;> fin_cases j <;> simp [baseDensity,S7Analytic.baseDensity]
theorem cast_A1 (q w : ℚ) : (A1 q w : ℝ)=S7Analytic.A1 q w := by
  simp [A1,S7Analytic.A1,cast_u13]
theorem cast_A2 (q w : ℚ) : (A2 q w : ℝ)=S7Analytic.A2 q w := by
  simp [A2,S7Analytic.A2,cast_u13]
theorem cast_slopeDensity (q w : ℚ) (i j : Fin 7) :
    (slopeDensity q w i j : ℝ)=S7Analytic.slopeDensity q w i j := by
  fin_cases i <;> fin_cases j <;> simp [slopeDensity,S7Analytic.slopeDensity,cast_A1,cast_A2]
theorem cast_preliminary (q w h : ℚ) (i j : Fin 7) :
    (preliminary q w h i j : ℝ)=S7Analytic.preliminary q w h i j := by
  simp [preliminary,S7Analytic.preliminary,cast_baseDensity,cast_slopeDensity]
theorem cast_gain (q w h : ℚ) (i j : Fin 7) :
    (gain q w h i j : ℝ)=S7Analytic.gain q w h i j := by
  simp [gain,S7Analytic.gain,cast_mass,cast_sine]
theorem cast_residual (q w h : ℚ) (i : Fin 7) :
    (residual q w h i : ℝ)=S7Analytic.residual q w h i := by
  simp [residual,S7Analytic.residual,cast_preliminary,cast_gain]
theorem cast_flow (r : Fin 7→ℚ) (i : Fin 6) :
    (flow r i : ℝ)=S7PathRepair.flow (fun j => (r j : ℝ)) i := by
  fin_cases i <;> simp [flow,S7PathRepair.flow]
theorem cast_edgeCorrection (r : Fin 7→ℚ) (W : Fin 7→Fin 7→ℚ) (i : Fin 6) :
    (edgeCorrection r W i : ℝ)=S7PathRepair.edgeCorrection
      (fun j => (r j : ℝ)) (fun j k => (W j k : ℝ)) i := by
  fin_cases i <;> simp [edgeCorrection,S7PathRepair.edgeCorrection,cast_flow]
theorem cast_correction (d : Fin 6→ℚ) (i j : Fin 7) :
    (correction d i j : ℝ)=S7PathRepair.correction (fun k => (d k : ℝ)) i j := by
  fin_cases i <;> fin_cases j <;> simp [correction,S7PathRepair.correction]
theorem cast_density (q w h : ℚ) (i j : Fin 7) :
    (density q w h i j : ℝ)=S7Analytic.density q w h i j := by
  simp [density,S7Analytic.density,cast_preliminary,cast_correction,cast_edgeCorrection,
    cast_residual,cast_gain]

end KuramotoCore.S7Rational

#print axioms KuramotoCore.S7Rational.cast_mass
#print axioms KuramotoCore.S7Rational.cast_density
