import HullCertA700P0
import HullCertA700P1
import HullCertA700P2
import HullCertA700P3
import HullCertA700G0
import HullCertA700G1
import HullCertA700G2
import HullCertA700G3
import HullCertB700P0
import HullCertB700P1
import HullCertB700P2
import HullCertB700P3
import HullCertB700G0
import HullCertB700G1
import HullCertB700G2
import HullCertB700G3

namespace KuramotoCore.Round12.Hull
set_option maxRecDepth 10000
set_option maxHeartbeats 60000000

theorem allA700P : ∀i j : Fin 4,i≤j → Safe priceA700 false i j := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact safeA700P00
  · exact safeA700P01
  · exact safeA700P02
  · exact safeA700P03
  · exact False.elim ((by decide : ¬ ((1:Fin 4)≤0)) hij)
  · exact safeA700P11
  · exact safeA700P12
  · exact safeA700P13
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤0)) hij)
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤1)) hij)
  · exact safeA700P22
  · exact safeA700P23
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤0)) hij)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤1)) hij)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤2)) hij)
  · exact safeA700P33

theorem allA700G : ∀i j : Fin 4,i≤j → Safe priceA700 true i j := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact safeA700G00
  · exact safeA700G01
  · exact safeA700G02
  · exact safeA700G03
  · exact False.elim ((by decide : ¬ ((1:Fin 4)≤0)) hij)
  · exact safeA700G11
  · exact safeA700G12
  · exact safeA700G13
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤0)) hij)
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤1)) hij)
  · exact safeA700G22
  · exact safeA700G23
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤0)) hij)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤1)) hij)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤2)) hij)
  · exact safeA700G33

theorem allB700P : ∀i j : Fin 4,i≤j → Safe priceB700 false i j := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact safeB700P00
  · exact safeB700P01
  · exact safeB700P02
  · exact safeB700P03
  · exact False.elim ((by decide : ¬ ((1:Fin 4)≤0)) hij)
  · exact safeB700P11
  · exact safeB700P12
  · exact safeB700P13
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤0)) hij)
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤1)) hij)
  · exact safeB700P22
  · exact safeB700P23
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤0)) hij)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤1)) hij)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤2)) hij)
  · exact safeB700P33

theorem allB700G : ∀i j : Fin 4,i≤j → Safe priceB700 true i j := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact safeB700G00
  · exact safeB700G01
  · exact safeB700G02
  · exact safeB700G03
  · exact False.elim ((by decide : ¬ ((1:Fin 4)≤0)) hij)
  · exact safeB700G11
  · exact safeB700G12
  · exact safeB700G13
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤0)) hij)
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤1)) hij)
  · exact safeB700G22
  · exact safeB700G23
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤0)) hij)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤1)) hij)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤2)) hij)
  · exact safeB700G33


end KuramotoCore.Round12.Hull
