import S7ScaledCosine

open scoped BigOperators

namespace KuramotoCore.S7Analytic

def groupValue (y : Fin 6→ℝ) : Fin 7→ℝ := ![y 0,y 0,y 1,y 1,y 2,y 2,0]
noncomputable def breathing (y : Fin 6→ℝ) : Fin 7→ℝ :=
  ![-y 3/2,y 3/2,-y 4/2,y 4/2,-y 5/2,y 5/2,0]
noncomputable def displacement (h : ℝ) (y : Fin 6→ℝ) (i : Fin 7) : ℝ :=
  groupValue y i+h*breathing y i

def internalCode : Fin 7→Fin 7→ℕ :=
  ![![1,1,0,0,0,0,0],![1,1,0,0,0,0,0],![0,0,1,1,0,0,0],
    ![0,0,1,1,0,0,0],![0,0,0,0,1,1,0],![0,0,0,0,1,1,0],![0,0,0,0,0,0,1]]

noncomputable def baseCancelTerm (q w h : ℝ) (y : Fin 6→ℝ) (i j : Fin 7) : ℝ :=
  if neighborCode i j=1 then mass q i*mass q j*baseDensity q i j*scaledCosine w h i j*
    (groupValue y i-groupValue y j)^2 else 0

theorem base_cancellation (q w h : ℝ) (y : Fin 6→ℝ) :
    (∑ i, ∑ j, baseCancelTerm q w h y i j)=0 := by
  simp [baseCancelTerm,neighborCode,baseDensity,scaledCosine,mass,groupValue,Fin.sum_univ_succ]
  ring

noncomputable def preScaledTerm (q w h : ℝ) (y : Fin 6→ℝ) (i j : Fin 7) : ℝ :=
  if internalCode i j=1 then mass q i*mass q j*cosine w h i j*(breathing y i-breathing y j)^2 else
  if neighborCode i j=1 then mass q i*mass q j*scaledCosine w h i j*
    (baseDensity q i j*(2*(groupValue y i-groupValue y j)*(breathing y i-breathing y j)+
      h*(breathing y i-breathing y j)^2)+
      slopeDensity q w i j*((groupValue y i-groupValue y j)+h*(breathing y i-breathing y j))^2) else 0

theorem internal_zero_of_neighbor (i j : Fin 7) (hn : neighborCode i j=1) : internalCode i j=0 := by
  fin_cases i <;> fin_cases j <;> norm_num [neighborCode,internalCode] at hn ⊢

theorem preliminary_term_scaled (q w h : ℝ) (y : Fin 6→ℝ) (i j : Fin 7) :
    mass q i*mass q j*preliminary q w h i j*cosine w h i j*
      (displacement h y i-displacement h y j)^2=
        h^2*preScaledTerm q w h y i j+h*baseCancelTerm q w h y i j := by
  by_cases hn : neighborCode i j=1
  · rw [cosine_eq_scaled w h i j hn]
    simp only [preScaledTerm,baseCancelTerm,hn,if_true,internal_zero_of_neighbor i j hn,
      show ¬(0:ℕ)=1 by decide,if_false,preliminary,displacement]
    ring
  · fin_cases i <;> fin_cases j <;> simp [neighborCode] at hn
    all_goals simp [preScaledTerm,baseCancelTerm,internalCode,neighborCode,preliminary,
      baseDensity,slopeDensity,displacement,groupValue,breathing]
    all_goals ring

noncomputable def preliminaryForm (q w h : ℝ) (y : Fin 6→ℝ) : ℝ :=
  (1/2:ℝ)*∑ i, ∑ j, mass q i*mass q j*preliminary q w h i j*cosine w h i j*
    (displacement h y i-displacement h y j)^2

noncomputable def preScaledForm (q w h : ℝ) (y : Fin 6→ℝ) : ℝ :=
  (1/2:ℝ)*∑ i, ∑ j, preScaledTerm q w h y i j

theorem preliminaryForm_eq_scaled (q w h : ℝ) (y : Fin 6→ℝ) :
    preliminaryForm q w h y=h^2*preScaledForm q w h y := by
  unfold preliminaryForm preScaledForm
  simp_rw [preliminary_term_scaled,Finset.sum_add_distrib]
  simp only [← Finset.mul_sum,base_cancellation,mul_zero,add_zero]
  ring

theorem cosine_continuous (w : ℝ) (i j : Fin 7) : Continuous (fun h => cosine w h i j) := by
  have he : (fun h => cosine w h i j)=fun h => Real.cos (phase w h i-phase w h j) := by
    funext h
    rw [phase_cos_sub]
  rw [he]
  exact Real.continuous_cos.comp ((phase_continuous w i).sub (phase_continuous w j))

theorem preScaledForm_continuous (q w : ℝ) (y : Fin 6→ℝ) :
    Continuous (fun h => preScaledForm q w h y) := by
  unfold preScaledForm
  apply continuous_const.mul
  apply continuous_finset_sum
  intro i hi
  apply continuous_finset_sum
  intro j hj
  have hc := cosine_continuous w i j
  have hs := scaledCosine_continuous w i j
  unfold preScaledTerm
  split_ifs <;> fun_prop

end KuramotoCore.S7Analytic

#print axioms KuramotoCore.S7Analytic.preliminaryForm_eq_scaled
#print axioms KuramotoCore.S7Analytic.preScaledForm_continuous
