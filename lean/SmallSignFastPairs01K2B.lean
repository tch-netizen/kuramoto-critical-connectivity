import SmallSignFastTicket
import SmallModel01

namespace KuramotoCore.Round12.SmallSign.Fast
open SmallArc
noncomputable section
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

def tag01_2_25 : Ticket := ⟨(1,false), (2,true), .leaf, .leaf, .regular .leaf (.node false (.node false (.node true (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) (.node false .leaf .leaf)) (.node true (.node true .leaf .leaf) .leaf)) .leaf)⟩
def tag01_2_26 : Ticket := ⟨(1,false), (3,false), .leaf, .leaf, .plain .leaf⟩
theorem signed01_2_9 :
    Entry model01_2 (1,false) (2,true) ∧
    Entry model01_2 (1,false) (3,false) :=
  run_pair model01_2 tag01_2_25 tag01_2_26 (by decide +kernel)

def tag01_2_27 : Ticket := ⟨(1,false), (3,true), .leaf, .leaf, .plain .leaf⟩
def tag01_2_33 : Ticket := ⟨(1,true), (1,true), (.node true .leaf .leaf), (.node true .leaf .leaf), .regular .leaf .leaf⟩
theorem signed01_2_10 :
    Entry model01_2 (1,false) (3,true) ∧
    Entry model01_2 (1,true) (1,true) :=
  run_pair model01_2 tag01_2_27 tag01_2_33 (by decide +kernel)

def tag01_2_34 : Ticket := ⟨(1,true), (2,false), (.node false .leaf .leaf), .leaf, .regular (.node false (.node false (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf) (.node false .leaf (.node true (.node true (.node true (.node false (.node false .leaf (.node true (.node true (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf) .leaf) .leaf)) (.node true (.node true (.node true (.node false (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf))) (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf)) (.node false (.node true .leaf (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) (.node true (.node true .leaf .leaf) .leaf))⟩
def tag01_2_35 : Ticket := ⟨(1,true), (2,true), (.node false (.node false .leaf .leaf) .leaf), .leaf, .regular .leaf .leaf⟩
theorem signed01_2_11 :
    Entry model01_2 (1,true) (2,false) ∧
    Entry model01_2 (1,true) (2,true) :=
  run_pair model01_2 tag01_2_34 tag01_2_35 (by decide +kernel)

def tag01_2_36 : Ticket := ⟨(1,true), (3,false), .leaf, .leaf, .plain .leaf⟩
def tag01_2_37 : Ticket := ⟨(1,true), (3,true), .leaf, .leaf, .plain .leaf⟩
theorem signed01_2_12 :
    Entry model01_2 (1,true) (3,false) ∧
    Entry model01_2 (1,true) (3,true) :=
  run_pair model01_2 tag01_2_36 tag01_2_37 (by decide +kernel)

def tag01_2_44 : Ticket := ⟨(2,false), (2,false), .leaf, .leaf, .regular .leaf .leaf⟩
def tag01_2_45 : Ticket := ⟨(2,false), (2,true), .leaf, .leaf, .regular .leaf .leaf⟩
theorem signed01_2_13 :
    Entry model01_2 (2,false) (2,false) ∧
    Entry model01_2 (2,false) (2,true) :=
  run_pair model01_2 tag01_2_44 tag01_2_45 (by decide +kernel)

def tag01_2_46 : Ticket := ⟨(2,false), (3,false), .leaf, .leaf, .regular .leaf .leaf⟩
def tag01_2_47 : Ticket := ⟨(2,false), (3,true), .leaf, .leaf, .regular (.node false (.node false (.node true (.node true (.node false .leaf .leaf) (.node false .leaf .leaf)) .leaf) (.node true .leaf .leaf)) .leaf) .leaf⟩
theorem signed01_2_14 :
    Entry model01_2 (2,false) (3,false) ∧
    Entry model01_2 (2,false) (3,true) :=
  run_pair model01_2 tag01_2_46 tag01_2_47 (by decide +kernel)

def tag01_2_55 : Ticket := ⟨(2,true), (2,true), .leaf, .leaf, .regular .leaf .leaf⟩
def tag01_2_56 : Ticket := ⟨(2,true), (3,false), .leaf, .leaf, .regular (.node false (.node false (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf) .leaf) (.node false (.node false (.node true .leaf (.node false (.node false .leaf .leaf) .leaf)) (.node true (.node true (.node true (.node false (.node true .leaf .leaf) (.node false (.node true (.node true (.node false (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf)) .leaf)⟩
theorem signed01_2_15 :
    Entry model01_2 (2,true) (2,true) ∧
    Entry model01_2 (2,true) (3,false) :=
  run_pair model01_2 tag01_2_55 tag01_2_56 (by decide +kernel)

def tag01_2_57 : Ticket := ⟨(2,true), (3,true), .leaf, .leaf, .regular .leaf .leaf⟩
def tag01_2_66 : Ticket := ⟨(3,false), (3,false), .leaf, .leaf, .regular .leaf .leaf⟩
theorem signed01_2_16 :
    Entry model01_2 (2,true) (3,true) ∧
    Entry model01_2 (3,false) (3,false) :=
  run_pair model01_2 tag01_2_57 tag01_2_66 (by decide +kernel)

def tag01_2_67 : Ticket := ⟨(3,false), (3,true), .leaf, .leaf, .regular .leaf .leaf⟩
def tag01_2_77 : Ticket := ⟨(3,true), (3,true), .leaf, .leaf, .regular .leaf .leaf⟩
theorem signed01_2_17 :
    Entry model01_2 (3,false) (3,true) ∧
    Entry model01_2 (3,true) (3,true) :=
  run_pair model01_2 tag01_2_67 tag01_2_77 (by decide +kernel)


end

#print axioms tag01_2_25
#print axioms tag01_2_26
#print axioms signed01_2_9
#print axioms tag01_2_27
#print axioms tag01_2_33
#print axioms signed01_2_10
#print axioms tag01_2_34
#print axioms tag01_2_35
#print axioms signed01_2_11
#print axioms tag01_2_36
#print axioms tag01_2_37
#print axioms signed01_2_12
#print axioms tag01_2_44
#print axioms tag01_2_45
#print axioms signed01_2_13
#print axioms tag01_2_46
#print axioms tag01_2_47
#print axioms signed01_2_14
#print axioms tag01_2_55
#print axioms tag01_2_56
#print axioms signed01_2_15
#print axioms tag01_2_57
#print axioms tag01_2_66
#print axioms signed01_2_16
#print axioms tag01_2_67
#print axioms tag01_2_77
#print axioms signed01_2_17

end KuramotoCore.Round12.SmallSign.Fast
