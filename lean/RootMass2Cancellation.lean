import RootMass2Response

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootMass2.Critical
open RootAlgebraicIntervals

theorem cosMatrix_symmetric (q : ℝ) (i j : Fin 5) : cosMatrix q 2 i j=cosMatrix q 2 j i := by
  rw [cosMatrix_representation]
  unfold rankTwoMatrix
  ring

theorem sinMatrix_symmetric (q : ℝ) (i j : Fin 5) : sinMatrix q 2 i j=sinMatrix q 2 j i := by
  rw [sinMatrix_representation]
  unfold rankTwoMatrix
  ring

theorem matrixZ_zero (q : ℝ) (i : Fin 4) :
    matrixZ (beta q 2) (gamma q 2) (cov q 2) (cosMatrix q 2) (sinMatrix q 2) i=0 := by
  fin_cases i
  · have hc : e3136 q=e3135 q := cosMatrix_symmetric q 1 0
    have hs : e3150 q=e3148 q := sinMatrix_symmetric q 1 0
    change e3205 q-e2 q-(e3165 q+e3197 q)+
      (0:ℝ)*(e3135 q+e3136 q)+(-2:ℝ)*(e3148 q+e3150 q)=0
    simp only [hc,hs]
    dsimp only [e1,e2,e26,e46,e3201,e3202,e3203,e3204,e3205]
    ring
  · have hc : e251 q=e240 q := cosMatrix_symmetric q 2 0
    have hs : e3154 q=e3149 q := sinMatrix_symmetric q 2 0
    change e3208 q-e3198 q-(e3167 q+e3175 q)+
      (2:ℝ)*(e240 q+e251 q)+(0:ℝ)*(e3149 q+e3154 q)=0
    simp only [hc,hs]
    dsimp only [e1,e2,e26,e316,e317,e318,e3175,e3198,e3206,e3207,e3208]
    ring
  · have hc : e3121 q=e3121 q := cosMatrix_symmetric q 3 0
    have hs : e3129 q=e3129 q := sinMatrix_symmetric q 3 0
    change e3214 q-e3199 q-(e3176 q+e3185 q)+
      (0:ℝ)*(e3121 q+e3121 q)+(2:ℝ)*(e3129 q+e3129 q)=0

    dsimp only [e1,e2,e3121,e3129,e3176,e3185,e3199,e3214]
    ring
  · have hc : e241 q=e238 q := cosMatrix_symmetric q 4 0
    have hs : e3154 q=e3149 q := sinMatrix_symmetric q 4 0
    change e3217 q-e3200 q-(e3186 q+e3195 q)+
      (-2:ℝ)*(e238 q+e241 q)+(0:ℝ)*(e3149 q+e3154 q)=0
    simp only [hc,hs]
    dsimp only [e1,e2,e26,e46,e305,e306,e307,e3186,e3200,e3215,e3216,e3217]
    ring

theorem matrixC_zero (q : ℝ) (e : Fin 4) :
    matrixC (cov q 2) (cosMatrix q 2) (sinMatrix q 2) e=0 := by
  have hc0 : e3136 q=e3135 q := cosMatrix_symmetric q 1 0
  have hs0 : e3150 q=e3148 q := sinMatrix_symmetric q 1 0
  have hc1 : e251 q=e240 q := cosMatrix_symmetric q 2 0
  have hs1 : e3154 q=e3149 q := sinMatrix_symmetric q 2 0
  have hc2 : e3121 q=e3121 q := cosMatrix_symmetric q 3 0
  have hs2 : e3129 q=e3129 q := sinMatrix_symmetric q 3 0
  have hc3 : e241 q=e238 q := cosMatrix_symmetric q 4 0
  have hs3 : e3154 q=e3149 q := sinMatrix_symmetric q 4 0
  have hsucc : ∀ i : Fin 4,i.succ=(![1,2,3,4] : Fin 4→Fin 5) i := by
    intro i
    fin_cases i <;> rfl
  fin_cases e
  · norm_num [matrixC,cov,cosMatrix,sinMatrix,hsucc,Fin.sum_univ_succ]
    simp [Fin.succ]
    simp only [hc0,hc1,hc2,hc3,hs0,hs1,hs2,hs3]
    dsimp only [e1,e2,e15,e271,e3121,e3129,e3160,e3161,e3162,e3163,e3164]
    ring
  · norm_num [matrixC,cov,cosMatrix,sinMatrix,hsucc,Fin.sum_univ_succ]
    simp [Fin.succ]
    simp only [hc0,hc1,hc2,hc3,hs0,hs1,hs2,hs3]
    dsimp only [e1,e2,e15,e271,e3121,e3129,e3168,e3169,e3172,e3173,e3174]
    ring
  · norm_num [matrixC,cov,cosMatrix,sinMatrix,hsucc,Fin.sum_univ_succ]
    simp [Fin.succ]
    simp only [hc0,hc1,hc2,hc3,hs0,hs1,hs2,hs3]
    dsimp only [e1,e2,e15,e3121,e3129,e3168,e3181,e3182,e3183,e3184]
    ring
  · norm_num [matrixC,cov,cosMatrix,sinMatrix,hsucc,Fin.sum_univ_succ]
    simp [Fin.succ]
    simp only [hc0,hc1,hc2,hc3,hs0,hs1,hs2,hs3]
    dsimp only [e1,e2,e3121,e3129,e3191,e3192,e3193,e3194]
    ring

end KuramotoCore.QuarterKernel.RootMass2.Critical
#print axioms KuramotoCore.QuarterKernel.RootMass2.Critical.cosMatrix_symmetric
#print axioms KuramotoCore.QuarterKernel.RootMass2.Critical.sinMatrix_symmetric
#print axioms KuramotoCore.QuarterKernel.RootMass2.Critical.matrixZ_zero
#print axioms KuramotoCore.QuarterKernel.RootMass2.Critical.matrixC_zero
