import RootMass1Response

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootMass1.Critical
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
  · have hc : e228 q=e226 q := cosMatrix_symmetric q 1 0
    have hs : e241 q=e238 q := sinMatrix_symmetric q 1 0
    change e1820 q-e1815 q-(e266 q+e1810 q)+
      (0:ℝ)*(e226 q+e228 q)+(-2:ℝ)*(e238 q+e241 q)=0
    simp only [hc,hs]
    dsimp only [e1,e2,e26,e46,e305,e306,e307,e1810,e1815,e1818,e1819,e1820]
    ring
  · have hc : e232 q=e227 q := cosMatrix_symmetric q 2 0
    have hs : e246 q=e239 q := sinMatrix_symmetric q 2 0
    change e313 q-e2 q-(e268 q+e276 q)+
      (2:ℝ)*(e227 q+e232 q)+(0:ℝ)*(e239 q+e246 q)=0
    simp only [hc,hs]
    dsimp only [e1,e2,e26,e309,e310,e311,e312,e313]
    ring
  · have hc : e228 q=e226 q := cosMatrix_symmetric q 3 0
    have hs : e251 q=e240 q := sinMatrix_symmetric q 3 0
    change e1823 q-e1816 q-(e278 q+e1800 q)+
      (0:ℝ)*(e226 q+e228 q)+(2:ℝ)*(e240 q+e251 q)=0
    simp only [hc,hs]
    dsimp only [e1,e2,e26,e316,e317,e318,e1800,e1816,e1821,e1822,e1823]
    ring
  · have hc : e1774 q=e1774 q := cosMatrix_symmetric q 4 0
    have hs : e1780 q=e1780 q := sinMatrix_symmetric q 4 0
    change e1829 q-e1817 q-(e1801 q+e1809 q)+
      (-2:ℝ)*(e1774 q+e1774 q)+(0:ℝ)*(e1780 q+e1780 q)=0

    dsimp only [e1,e2,e1774,e1780,e1801,e1809,e1817,e1829]
    ring

theorem matrixC_zero (q : ℝ) (e : Fin 4) :
    matrixC (cov q 2) (cosMatrix q 2) (sinMatrix q 2) e=0 := by
  have hc0 : e228 q=e226 q := cosMatrix_symmetric q 1 0
  have hs0 : e241 q=e238 q := sinMatrix_symmetric q 1 0
  have hc1 : e232 q=e227 q := cosMatrix_symmetric q 2 0
  have hs1 : e246 q=e239 q := sinMatrix_symmetric q 2 0
  have hc2 : e228 q=e226 q := cosMatrix_symmetric q 3 0
  have hs2 : e251 q=e240 q := sinMatrix_symmetric q 3 0
  have hc3 : e1774 q=e1774 q := cosMatrix_symmetric q 4 0
  have hs3 : e1780 q=e1780 q := sinMatrix_symmetric q 4 0
  have hsucc : ∀ i : Fin 4,i.succ=(![1,2,3,4] : Fin 4→Fin 5) i := by
    intro i
    fin_cases i <;> rfl
  fin_cases e
  · norm_num [matrixC,cov,cosMatrix,sinMatrix,hsucc,Fin.sum_univ_succ]
    simp [Fin.succ]
    simp only [hc0,hc1,hc2,hc3,hs0,hs1,hs2,hs3]
    dsimp only [e1,e2,e15,e259,e260,e261,e262,e263,e264,e1774,e1780]
    ring
  · norm_num [matrixC,cov,cosMatrix,sinMatrix,hsucc,Fin.sum_univ_succ]
    simp [Fin.succ]
    simp only [hc0,hc1,hc2,hc3,hs0,hs1,hs2,hs3]
    dsimp only [e1,e2,e15,e259,e261,e269,e270,e271,e272,e273,e274,e1774,e1780]
    ring
  · norm_num [matrixC,cov,cosMatrix,sinMatrix,hsucc,Fin.sum_univ_succ]
    simp [Fin.succ]
    simp only [hc0,hc1,hc2,hc3,hs0,hs1,hs2,hs3]
    dsimp only [e1,e2,e15,e271,e279,e1774,e1780,e1797,e1798,e1799]
    ring
  · norm_num [matrixC,cov,cosMatrix,sinMatrix,hsucc,Fin.sum_univ_succ]
    simp [Fin.succ]
    simp only [hc0,hc1,hc2,hc3,hs0,hs1,hs2,hs3]
    dsimp only [e1,e2,e290,e1774,e1780,e1806,e1807,e1808]
    ring

end KuramotoCore.QuarterKernel.RootMass1.Critical
#print axioms KuramotoCore.QuarterKernel.RootMass1.Critical.cosMatrix_symmetric
#print axioms KuramotoCore.QuarterKernel.RootMass1.Critical.sinMatrix_symmetric
#print axioms KuramotoCore.QuarterKernel.RootMass1.Critical.matrixZ_zero
#print axioms KuramotoCore.QuarterKernel.RootMass1.Critical.matrixC_zero
