import HullBridgeDefs

namespace KuramotoCore.Round12.Hull
open Bridge

def plan6975 : Plan where
  density := 697500
  axis r := if r then 37570 else 44200
  diag r := if r then 44500 else 50000
  joint r := if r then 208080 else 240000
  weight r := if r then
    ![![0,0,68,932],![0,0,932,68],![349,450,39,162],![450,349,162,39],
      ![555,0,0,445],![928,0,52,20],![631,89,0,280],![873,79,0,48]]
    else
    ![![4,23,3,970],![23,4,970,3],![285,561,41,113],![561,285,113,41],
      ![550,1,3,446],![956,0,44,0],![608,75,5,312],![918,45,0,37]]

theorem weight6975_nonneg (r : Bool) (i : Fin 8) (j : Fin 4) :
    0≤plan6975.weight r i j := by
  cases r <;> fin_cases i <;> fin_cases j <;> decide +kernel

#print axioms plan6975
#print axioms weight6975_nonneg

end KuramotoCore.Round12.Hull
