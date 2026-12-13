import ConeUpper6975P0
import ConeUpper6975P1
import ConeUpper6975G0
import ConeUpper6975G1
import ConeUpper6975Facts

namespace KuramotoCore.Round12.Cone.ConeUpper6975
open Hull
set_option maxRecDepth 10000
set_option maxHeartbeats 120000000

theorem allP : ∀i j : Fin 4,i≤j → Cone.Safe p false i j := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact safeP00
  · exact safeP01
  · exact safeP02
  · exact safeP03
  · exact False.elim ((by decide : ¬ ((1:Fin 4)≤0)) hij)
  · exact safeP11
  · exact safeP12
  · exact safeP13
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤0)) hij)
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤1)) hij)
  · exact safeP22
  · exact safeP23
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤0)) hij)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤1)) hij)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤2)) hij)
  · exact safeP33

theorem allG : ∀i j : Fin 4,i≤j → Cone.Safe p true i j := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact safeG00
  · exact safeG01
  · exact safeG02
  · exact safeG03
  · exact False.elim ((by decide : ¬ ((1:Fin 4)≤0)) hij)
  · exact safeG11
  · exact safeG12
  · exact safeG13
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤0)) hij)
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤1)) hij)
  · exact safeG22
  · exact safeG23
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤0)) hij)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤1)) hij)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤2)) hij)
  · exact safeG33

theorem valid : p.Valid := by
  obtain ⟨hp,hk⟩ := Cone.signs p symmD allP allG
  exact ⟨balance,by decide +kernel,psdL,psdM,degree,hp,hk⟩

end KuramotoCore.Round12.Cone.ConeUpper6975

#print axioms KuramotoCore.Round12.Cone.ConeUpper6975.valid
