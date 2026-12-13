import SmallSignFastTicket
import SmallModel01

namespace KuramotoCore.Round12.SmallSign.Fast
open SmallArc
noncomputable section
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

def tag01_3_25 : Ticket := ⟨(1,false), (2,true), .leaf, (.node true .leaf .leaf), .regular .leaf (.node false (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf)⟩
def tag01_3_26 : Ticket := ⟨(1,false), (3,false), .leaf, .leaf, .plain .leaf⟩
theorem signed01_3_9 :
    Entry model01_3 (1,false) (2,true) ∧
    Entry model01_3 (1,false) (3,false) :=
  run_pair model01_3 tag01_3_25 tag01_3_26 (by decide +kernel)

def tag01_3_27 : Ticket := ⟨(1,false), (3,true), .leaf, (.node false .leaf (.node false (.node true .leaf .leaf) .leaf)), .plain .leaf⟩
def tag01_3_33 : Ticket := ⟨(1,true), (1,true), .leaf, .leaf, .regular .leaf .leaf⟩
theorem signed01_3_10 :
    Entry model01_3 (1,false) (3,true) ∧
    Entry model01_3 (1,true) (1,true) :=
  run_pair model01_3 tag01_3_27 tag01_3_33 (by decide +kernel)

def tag01_3_34 : Ticket := ⟨(1,true), (2,false), .leaf, .leaf, .regular (.node true (.node true (.node true .leaf .leaf) .leaf) (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) (.node false (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf))⟩
def tag01_3_35 : Ticket := ⟨(1,true), (2,true), .leaf, .leaf, .regular .leaf .leaf⟩
theorem signed01_3_11 :
    Entry model01_3 (1,true) (2,false) ∧
    Entry model01_3 (1,true) (2,true) :=
  run_pair model01_3 tag01_3_34 tag01_3_35 (by decide +kernel)

def tag01_3_36 : Ticket := ⟨(1,true), (3,false), (.node false .leaf .leaf), .leaf, .plain .leaf⟩
def tag01_3_37 : Ticket := ⟨(1,true), (3,true), .leaf, .leaf, .plain .leaf⟩
theorem signed01_3_12 :
    Entry model01_3 (1,true) (3,false) ∧
    Entry model01_3 (1,true) (3,true) :=
  run_pair model01_3 tag01_3_36 tag01_3_37 (by decide +kernel)

def tag01_3_44 : Ticket := ⟨(2,false), (2,false), .leaf, .leaf, .regular .leaf .leaf⟩
def tag01_3_45 : Ticket := ⟨(2,false), (2,true), .leaf, .leaf, .regular .leaf .leaf⟩
theorem signed01_3_13 :
    Entry model01_3 (2,false) (2,false) ∧
    Entry model01_3 (2,false) (2,true) :=
  run_pair model01_3 tag01_3_44 tag01_3_45 (by decide +kernel)

def tag01_3_46 : Ticket := ⟨(2,false), (3,false), (.node false (.node false .leaf .leaf) .leaf), .leaf, .regular .leaf .leaf⟩
def tag01_3_47 : Ticket := ⟨(2,false), (3,true), (.node false .leaf .leaf), .leaf, .regular (.node false (.node true (.node false .leaf (.node true (.node true .leaf .leaf) .leaf)) .leaf) .leaf) .leaf⟩
theorem signed01_3_14 :
    Entry model01_3 (2,false) (3,false) ∧
    Entry model01_3 (2,false) (3,true) :=
  run_pair model01_3 tag01_3_46 tag01_3_47 (by decide +kernel)

def tag01_3_55 : Ticket := ⟨(2,true), (2,true), .leaf, .leaf, .regular .leaf .leaf⟩
def tag01_3_56 : Ticket := ⟨(2,true), (3,false), .leaf, .leaf, .regular (.node false (.node false (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf) (.node true .leaf .leaf)) (.node false (.node false (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf) (.node true (.node true (.node true (.node false (.node true .leaf .leaf) (.node true (.node true (.node false (.node true .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf))⟩
theorem signed01_3_15 :
    Entry model01_3 (2,true) (2,true) ∧
    Entry model01_3 (2,true) (3,false) :=
  run_pair model01_3 tag01_3_55 tag01_3_56 (by decide +kernel)

def tag01_3_57 : Ticket := ⟨(2,true), (3,true), (.node true (.node true (.node true (.node false (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf), (.node true .leaf .leaf), .regular .leaf .leaf⟩
def tag01_3_66 : Ticket := ⟨(3,false), (3,false), .leaf, .leaf, .regular .leaf .leaf⟩
theorem signed01_3_16 :
    Entry model01_3 (2,true) (3,true) ∧
    Entry model01_3 (3,false) (3,false) :=
  run_pair model01_3 tag01_3_57 tag01_3_66 (by decide +kernel)

def tag01_3_67 : Ticket := ⟨(3,false), (3,true), .leaf, .leaf, .regular .leaf .leaf⟩
def tag01_3_77 : Ticket := ⟨(3,true), (3,true), .leaf, .leaf, .regular .leaf .leaf⟩
theorem signed01_3_17 :
    Entry model01_3 (3,false) (3,true) ∧
    Entry model01_3 (3,true) (3,true) :=
  run_pair model01_3 tag01_3_67 tag01_3_77 (by decide +kernel)


end

#print axioms tag01_3_25
#print axioms tag01_3_26
#print axioms signed01_3_9
#print axioms tag01_3_27
#print axioms tag01_3_33
#print axioms signed01_3_10
#print axioms tag01_3_34
#print axioms tag01_3_35
#print axioms signed01_3_11
#print axioms tag01_3_36
#print axioms tag01_3_37
#print axioms signed01_3_12
#print axioms tag01_3_44
#print axioms tag01_3_45
#print axioms signed01_3_13
#print axioms tag01_3_46
#print axioms tag01_3_47
#print axioms signed01_3_14
#print axioms tag01_3_55
#print axioms tag01_3_56
#print axioms signed01_3_15
#print axioms tag01_3_57
#print axioms tag01_3_66
#print axioms signed01_3_16
#print axioms tag01_3_67
#print axioms tag01_3_77
#print axioms signed01_3_17

end KuramotoCore.Round12.SmallSign.Fast
