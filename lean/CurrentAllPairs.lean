import CurrentHardP0
import CurrentHardP1
import CurrentHardP2
import CurrentHardP3
import CurrentHardP4
import CurrentHardP5
import CurrentHardP6
import CurrentHardP7
import CurrentHardK0
import CurrentHardK1
import CurrentHardK2
import CurrentHardK3
import CurrentHardK4
import CurrentHardK5
import CurrentHardK6
import CurrentHardK7

noncomputable section
namespace KuramotoCore.Round12.Current
open Hull
set_option maxRecDepth 10000
set_option maxHeartbeats 120000000

theorem allHardP : ∀i j : Index,code i≤code j → Good hard false i j := by
  rintro ⟨i,a⟩ ⟨j,b⟩ hij
  fin_cases i <;> cases a <;> fin_cases j <;> cases b
  · exact hardP00
  · exact hardP01
  · exact hardP02
  · exact hardP03
  · exact hardP04
  · exact hardP05
  · exact hardP06
  · exact hardP07
  · exact False.elim ((by decide : ¬ (code (0,true)≤code (0,false))) hij)
  · exact hardP11
  · exact hardP12
  · exact hardP13
  · exact hardP14
  · exact hardP15
  · exact hardP16
  · exact hardP17
  · exact False.elim ((by decide : ¬ (code (1,false)≤code (0,false))) hij)
  · exact False.elim ((by decide : ¬ (code (1,false)≤code (0,true))) hij)
  · exact hardP22
  · exact hardP23
  · exact hardP24
  · exact hardP25
  · exact hardP26
  · exact hardP27
  · exact False.elim ((by decide : ¬ (code (1,true)≤code (0,false))) hij)
  · exact False.elim ((by decide : ¬ (code (1,true)≤code (0,true))) hij)
  · exact False.elim ((by decide : ¬ (code (1,true)≤code (1,false))) hij)
  · exact hardP33
  · exact hardP34
  · exact hardP35
  · exact hardP36
  · exact hardP37
  · exact False.elim ((by decide : ¬ (code (2,false)≤code (0,false))) hij)
  · exact False.elim ((by decide : ¬ (code (2,false)≤code (0,true))) hij)
  · exact False.elim ((by decide : ¬ (code (2,false)≤code (1,false))) hij)
  · exact False.elim ((by decide : ¬ (code (2,false)≤code (1,true))) hij)
  · exact hardP44
  · exact hardP45
  · exact hardP46
  · exact hardP47
  · exact False.elim ((by decide : ¬ (code (2,true)≤code (0,false))) hij)
  · exact False.elim ((by decide : ¬ (code (2,true)≤code (0,true))) hij)
  · exact False.elim ((by decide : ¬ (code (2,true)≤code (1,false))) hij)
  · exact False.elim ((by decide : ¬ (code (2,true)≤code (1,true))) hij)
  · exact False.elim ((by decide : ¬ (code (2,true)≤code (2,false))) hij)
  · exact hardP55
  · exact hardP56
  · exact hardP57
  · exact False.elim ((by decide : ¬ (code (3,false)≤code (0,false))) hij)
  · exact False.elim ((by decide : ¬ (code (3,false)≤code (0,true))) hij)
  · exact False.elim ((by decide : ¬ (code (3,false)≤code (1,false))) hij)
  · exact False.elim ((by decide : ¬ (code (3,false)≤code (1,true))) hij)
  · exact False.elim ((by decide : ¬ (code (3,false)≤code (2,false))) hij)
  · exact False.elim ((by decide : ¬ (code (3,false)≤code (2,true))) hij)
  · exact hardP66
  · exact hardP67
  · exact False.elim ((by decide : ¬ (code (3,true)≤code (0,false))) hij)
  · exact False.elim ((by decide : ¬ (code (3,true)≤code (0,true))) hij)
  · exact False.elim ((by decide : ¬ (code (3,true)≤code (1,false))) hij)
  · exact False.elim ((by decide : ¬ (code (3,true)≤code (1,true))) hij)
  · exact False.elim ((by decide : ¬ (code (3,true)≤code (2,false))) hij)
  · exact False.elim ((by decide : ¬ (code (3,true)≤code (2,true))) hij)
  · exact False.elim ((by decide : ¬ (code (3,true)≤code (3,false))) hij)
  · exact hardP77

theorem allHardK : ∀i j : Index,code i≤code j → Good hard true i j := by
  rintro ⟨i,a⟩ ⟨j,b⟩ hij
  fin_cases i <;> cases a <;> fin_cases j <;> cases b
  · exact hardK00
  · exact hardK01
  · exact hardK02
  · exact hardK03
  · exact hardK04
  · exact hardK05
  · exact hardK06
  · exact hardK07
  · exact False.elim ((by decide : ¬ (code (0,true)≤code (0,false))) hij)
  · exact hardK11
  · exact hardK12
  · exact hardK13
  · exact hardK14
  · exact hardK15
  · exact hardK16
  · exact hardK17
  · exact False.elim ((by decide : ¬ (code (1,false)≤code (0,false))) hij)
  · exact False.elim ((by decide : ¬ (code (1,false)≤code (0,true))) hij)
  · exact hardK22
  · exact hardK23
  · exact hardK24
  · exact hardK25
  · exact hardK26
  · exact hardK27
  · exact False.elim ((by decide : ¬ (code (1,true)≤code (0,false))) hij)
  · exact False.elim ((by decide : ¬ (code (1,true)≤code (0,true))) hij)
  · exact False.elim ((by decide : ¬ (code (1,true)≤code (1,false))) hij)
  · exact hardK33
  · exact hardK34
  · exact hardK35
  · exact hardK36
  · exact hardK37
  · exact False.elim ((by decide : ¬ (code (2,false)≤code (0,false))) hij)
  · exact False.elim ((by decide : ¬ (code (2,false)≤code (0,true))) hij)
  · exact False.elim ((by decide : ¬ (code (2,false)≤code (1,false))) hij)
  · exact False.elim ((by decide : ¬ (code (2,false)≤code (1,true))) hij)
  · exact hardK44
  · exact hardK45
  · exact hardK46
  · exact hardK47
  · exact False.elim ((by decide : ¬ (code (2,true)≤code (0,false))) hij)
  · exact False.elim ((by decide : ¬ (code (2,true)≤code (0,true))) hij)
  · exact False.elim ((by decide : ¬ (code (2,true)≤code (1,false))) hij)
  · exact False.elim ((by decide : ¬ (code (2,true)≤code (1,true))) hij)
  · exact False.elim ((by decide : ¬ (code (2,true)≤code (2,false))) hij)
  · exact hardK55
  · exact hardK56
  · exact hardK57
  · exact False.elim ((by decide : ¬ (code (3,false)≤code (0,false))) hij)
  · exact False.elim ((by decide : ¬ (code (3,false)≤code (0,true))) hij)
  · exact False.elim ((by decide : ¬ (code (3,false)≤code (1,false))) hij)
  · exact False.elim ((by decide : ¬ (code (3,false)≤code (1,true))) hij)
  · exact False.elim ((by decide : ¬ (code (3,false)≤code (2,false))) hij)
  · exact False.elim ((by decide : ¬ (code (3,false)≤code (2,true))) hij)
  · exact hardK66
  · exact hardK67
  · exact False.elim ((by decide : ¬ (code (3,true)≤code (0,false))) hij)
  · exact False.elim ((by decide : ¬ (code (3,true)≤code (0,true))) hij)
  · exact False.elim ((by decide : ¬ (code (3,true)≤code (1,false))) hij)
  · exact False.elim ((by decide : ¬ (code (3,true)≤code (1,true))) hij)
  · exact False.elim ((by decide : ¬ (code (3,true)≤code (2,false))) hij)
  · exact False.elim ((by decide : ¬ (code (3,true)≤code (2,true))) hij)
  · exact False.elim ((by decide : ¬ (code (3,true)≤code (3,false))) hij)
  · exact hardK77


end KuramotoCore.Round12.Current
end
