import HullCertA6975P0
import HullCertA6975P1
import HullCertA6975P2
import HullCertA6975P3
import HullCertA6975G0
import HullCertA6975G1
import HullCertA6975G2
import HullCertA6975G3
import HullCertB6975P0
import HullCertB6975P1
import HullCertB6975P2
import HullCertB6975P3
import HullCertB6975G0
import HullCertB6975G1
import HullCertB6975G2
import HullCertB6975G3

namespace KuramotoCore.Round12.Hull
set_option maxRecDepth 10000
set_option maxHeartbeats 180000000

theorem allA6975P : ∀i j : Fin 4,i≤j → Safe priceA6975 false i j := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact safeA6975P00
  · exact safeA6975P01
  · exact safeA6975P02
  · exact safeA6975P03
  · exact False.elim ((by decide : ¬ ((1:Fin 4)≤0)) hij)
  · exact safeA6975P11
  · exact safeA6975P12
  · exact safeA6975P13
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤0)) hij)
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤1)) hij)
  · exact safeA6975P22
  · exact safeA6975P23
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤0)) hij)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤1)) hij)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤2)) hij)
  · exact safeA6975P33

theorem allA6975G : ∀i j : Fin 4,i≤j → Safe priceA6975 true i j := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact safeA6975G00
  · exact safeA6975G01
  · exact safeA6975G02
  · exact safeA6975G03
  · exact False.elim ((by decide : ¬ ((1:Fin 4)≤0)) hij)
  · exact safeA6975G11
  · exact safeA6975G12
  · exact safeA6975G13
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤0)) hij)
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤1)) hij)
  · exact safeA6975G22
  · exact safeA6975G23
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤0)) hij)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤1)) hij)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤2)) hij)
  · exact safeA6975G33

theorem allB6975P : ∀i j : Fin 4,i≤j → Safe priceB6975 false i j := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact safeB6975P00
  · exact safeB6975P01
  · exact safeB6975P02
  · exact safeB6975P03
  · exact False.elim ((by decide : ¬ ((1:Fin 4)≤0)) hij)
  · exact safeB6975P11
  · exact safeB6975P12
  · exact safeB6975P13
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤0)) hij)
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤1)) hij)
  · exact safeB6975P22
  · exact safeB6975P23
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤0)) hij)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤1)) hij)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤2)) hij)
  · exact safeB6975P33

theorem allB6975G : ∀i j : Fin 4,i≤j → Safe priceB6975 true i j := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact safeB6975G00
  · exact safeB6975G01
  · exact safeB6975G02
  · exact safeB6975G03
  · exact False.elim ((by decide : ¬ ((1:Fin 4)≤0)) hij)
  · exact safeB6975G11
  · exact safeB6975G12
  · exact safeB6975G13
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤0)) hij)
  · exact False.elim ((by decide : ¬ ((2:Fin 4)≤1)) hij)
  · exact safeB6975G22
  · exact safeB6975G23
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤0)) hij)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤1)) hij)
  · exact False.elim ((by decide : ¬ ((3:Fin 4)≤2)) hij)
  · exact safeB6975G33


end KuramotoCore.Round12.Hull
