import S7Phases
import S7CornerAlgebra
import S7PathRepair

open scoped BigOperators

namespace KuramotoCore.S7Analytic

noncomputable def mass (q : ℝ) : Fin 7→ℝ :=
  ![1/(7+q),1/(7+q),1/(7+q),1/(7+q),1/(7+q),1/(7+q),(1+q)/(7+q)]

noncomputable def directionCos (w h : ℝ) : Fin 7→ℝ :=
  ![S7Physical.stereoCos (h/2),S7Physical.stereoCos (h/2),
    S7Physical.stereoSin (w*h/2),-S7Physical.stereoSin (w*h/2),
    -S7Physical.stereoCos (h/2),-S7Physical.stereoCos (h/2),0]

noncomputable def directionSin (w h : ℝ) : Fin 7→ℝ :=
  ![-S7Physical.stereoSin (h/2),S7Physical.stereoSin (h/2),
    S7Physical.stereoCos (w*h/2),S7Physical.stereoCos (w*h/2),
    S7Physical.stereoSin (h/2),-S7Physical.stereoSin (h/2),-1]

noncomputable def phase (w h : ℝ) : Phase 7 :=
  ![-(2*Real.arctan (h/2)),2*Real.arctan (h/2),
    Real.pi/2-2*Real.arctan (w*h/2),Real.pi/2+2*Real.arctan (w*h/2),
    Real.pi-2*Real.arctan (h/2),Real.pi+2*Real.arctan (h/2),3*Real.pi/2]

noncomputable def cosine (w h : ℝ) (i j : Fin 7) : ℝ :=
  directionCos w h i*directionCos w h j+directionSin w h i*directionSin w h j
noncomputable def sine (w h : ℝ) (i j : Fin 7) : ℝ :=
  directionSin w h i*directionCos w h j-directionCos w h i*directionSin w h j

def baseDensity (q : ℝ) : Fin 7→Fin 7→ℝ :=
  ![![1,1,1,q,0,0,1],![1,1,q,1,0,0,1],![1,q,1,1,1,q,0],
    ![q,1,1,1,q,1,0],![0,0,1,q,1,1,1],![0,0,q,1,1,1,1],![1,1,0,0,1,1,1]]

noncomputable def A1 (q w : ℝ) : ℝ := w*(w+1)-S7Corner.u13 q w/2
noncomputable def A2 (q w : ℝ) : ℝ := S7Corner.u13 q w/2-w*(w-1)

noncomputable def slopeDensity (q w : ℝ) : Fin 7→Fin 7→ℝ :=
  let k : ℝ := 19/10
  let a := A1 q w-k
  let b := A2 q w-k
  let c := (A1 q w+2-2*k)/(1+q)
  let d := (A2 q w-2-2*k)/(1+q)
  ![![0,0,a,-k,0,0,c],![0,0,b,-k,0,0,d],![a,b,0,0,-k,-k,0],
    ![-k,-k,0,0,b,a,0],![0,0,-k,b,0,0,d],![0,0,-k,a,0,0,c],![c,d,0,0,d,c,0]]

noncomputable def preliminary (q w h : ℝ) (i j : Fin 7) : ℝ :=
  baseDensity q i j+h*slopeDensity q w i j
noncomputable def gain (q w h : ℝ) (i j : Fin 7) : ℝ := mass q i*mass q j*sine w h i j
noncomputable def residual (q w h : ℝ) (i : Fin 7) : ℝ :=
  ∑ j, preliminary q w h i j*gain q w h i j
noncomputable def density (q w h : ℝ) (i j : Fin 7) : ℝ := preliminary q w h i j+
  S7PathRepair.correction (S7PathRepair.edgeCorrection (residual q w h) (gain q w h)) i j

def PathNonzero (W : Fin 7→Fin 7→ℝ) : Prop :=
  W 0 2≠0 ∧ W 2 4≠0 ∧ W 4 6≠0 ∧ W 6 5≠0 ∧ W 5 3≠0 ∧ W 3 1≠0

theorem phase_cos (w h : ℝ) (i : Fin 7) : Real.cos (phase w h i)=directionCos w h i := by
  have hp : 3*Real.pi/2=Real.pi+Real.pi/2 := by ring
  fin_cases i <;> simp [phase,directionCos,hp,Real.cos_add,Real.cos_sub,
    S7Physical.cos_double_arctan,S7Physical.sin_double_arctan]

theorem phase_sin (w h : ℝ) (i : Fin 7) : Real.sin (phase w h i)=directionSin w h i := by
  have hp : 3*Real.pi/2=Real.pi+Real.pi/2 := by ring
  fin_cases i <;> simp [phase,directionSin,hp,Real.sin_add,Real.sin_sub,
    S7Physical.cos_double_arctan,S7Physical.sin_double_arctan]

theorem phase_cos_sub (w h : ℝ) (i j : Fin 7) : Real.cos (phase w h i-phase w h j)=cosine w h i j := by
  simp [Real.cos_sub,phase_cos,phase_sin,cosine]

theorem phase_sin_sub (w h : ℝ) (i j : Fin 7) : Real.sin (phase w h i-phase w h j)=sine w h i j := by
  simp [Real.sin_sub,phase_cos,phase_sin,sine]

theorem mass_pos {q : ℝ} (hq : 0<q) (i : Fin 7) : 0 < mass q i := by
  fin_cases i <;> simp [mass] <;> positivity

theorem mass_sum {q : ℝ} (hq : 0<q) : ∑ i, mass q i=1 := by
  have hd : 7+q≠0 := by positivity
  simp [mass,Fin.sum_univ_succ]
  field_simp
  ring

theorem preliminary_symm (q w h : ℝ) (i j : Fin 7) : preliminary q w h i j=preliminary q w h j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem gain_skew (q w h : ℝ) (i j : Fin 7) : gain q w h j i= -gain q w h i j := by
  unfold gain sine
  ring

theorem density_symm (q w h : ℝ) (i j : Fin 7) : density q w h i j=density q w h j i := by
  unfold density
  rw [preliminary_symm q w h i j,S7PathRepair.correction_symm _ i j]

end KuramotoCore.S7Analytic

#print axioms KuramotoCore.S7Analytic.phase_cos_sub
#print axioms KuramotoCore.S7Analytic.gain_skew
