import SmallSignFastTicket
import SmallModel13

namespace KuramotoCore.Round12.SmallSign.Fast
open SmallArc
noncomputable section
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

def tag13_0_25 : Ticket := ⟨(1,false), (2,true), .leaf, .leaf, .regular (.node false .leaf (.node true (.node true (.node true (.node false .leaf (.node true (.node true .leaf .leaf) .leaf)) .leaf) .leaf) .leaf)) (.node false .leaf (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf))⟩
def tag13_0_26 : Ticket := ⟨(1,false), (3,false), (.node true .leaf .leaf), (.node true (.node true .leaf .leaf) .leaf), .plain .leaf⟩
theorem signed13_0_9 :
    Entry model13_0 (1,false) (2,true) ∧
    Entry model13_0 (1,false) (3,false) :=
  run_pair model13_0 tag13_0_25 tag13_0_26 (by decide +kernel)

def tag13_0_27 : Ticket := ⟨(1,false), (3,true), (.node true (.node true (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf) .leaf) .leaf), (.node true (.node true (.node true (.node false (.node true .leaf .leaf) (.node true .leaf .leaf)) .leaf) .leaf) .leaf), .plain (.node false .leaf .leaf)⟩
def tag13_0_33 : Ticket := ⟨(1,true), (1,true), .leaf, .leaf, .regular .leaf .leaf⟩
theorem signed13_0_10 :
    Entry model13_0 (1,false) (3,true) ∧
    Entry model13_0 (1,true) (1,true) :=
  run_pair model13_0 tag13_0_27 tag13_0_33 (by decide +kernel)

def tag13_0_34 : Ticket := ⟨(1,true), (2,false), .leaf, .leaf, .regular (.node false .leaf (.node true (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf) .leaf)) (.node false .leaf (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf))⟩
def tag13_0_35 : Ticket := ⟨(1,true), (2,true), .leaf, .leaf, .regular .leaf .leaf⟩
theorem signed13_0_11 :
    Entry model13_0 (1,true) (2,false) ∧
    Entry model13_0 (1,true) (2,true) :=
  run_pair model13_0 tag13_0_34 tag13_0_35 (by decide +kernel)

def tag13_0_36 : Ticket := ⟨(1,true), (3,false), (.node true .leaf .leaf), (.node true (.node true .leaf .leaf) .leaf), .plain .leaf⟩
def tag13_0_37 : Ticket := ⟨(1,true), (3,true), (.node true (.node true (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf) .leaf) .leaf), (.node true (.node true (.node true (.node false (.node true .leaf .leaf) (.node true .leaf .leaf)) .leaf) .leaf) .leaf), .plain .leaf⟩
theorem signed13_0_12 :
    Entry model13_0 (1,true) (3,false) ∧
    Entry model13_0 (1,true) (3,true) :=
  run_pair model13_0 tag13_0_36 tag13_0_37 (by decide +kernel)

def tag13_0_44 : Ticket := ⟨(2,false), (2,false), .leaf, .leaf, .regular .leaf .leaf⟩
def tag13_0_45 : Ticket := ⟨(2,false), (2,true), .leaf, .leaf, .regular .leaf .leaf⟩
theorem signed13_0_13 :
    Entry model13_0 (2,false) (2,false) ∧
    Entry model13_0 (2,false) (2,true) :=
  run_pair model13_0 tag13_0_44 tag13_0_45 (by decide +kernel)

def tag13_0_46 : Ticket := ⟨(2,false), (3,false), .leaf, .leaf, .regular .leaf .leaf⟩
def tag13_0_47 : Ticket := ⟨(2,false), (3,true), .leaf, .leaf, .regular (.node false (.node true (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf⟩
theorem signed13_0_14 :
    Entry model13_0 (2,false) (3,false) ∧
    Entry model13_0 (2,false) (3,true) :=
  run_pair model13_0 tag13_0_46 tag13_0_47 (by decide +kernel)

def tag13_0_55 : Ticket := ⟨(2,true), (2,true), .leaf, .leaf, .regular .leaf .leaf⟩
def tag13_0_56 : Ticket := ⟨(2,true), (3,false), .leaf, .leaf, .regular (.node false (.node false (.node true (.node false .leaf (.node true (.node true (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf) .leaf) .leaf)) (.node false .leaf (.node false .leaf .leaf))) (.node true (.node true (.node false (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) (.node true .leaf .leaf)) (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)⟩
theorem signed13_0_15 :
    Entry model13_0 (2,true) (2,true) ∧
    Entry model13_0 (2,true) (3,false) :=
  run_pair model13_0 tag13_0_55 tag13_0_56 (by decide +kernel)

def tag13_0_57 : Ticket := ⟨(2,true), (3,true), .leaf, .leaf, .regular .leaf .leaf⟩
def tag13_0_66 : Ticket := ⟨(3,false), (3,false), (.node true (.node true (.node true (.node false .leaf (.node true (.node true .leaf .leaf) .leaf)) .leaf) .leaf) .leaf), (.node true (.node true (.node true (.node false .leaf (.node true (.node true .leaf .leaf) .leaf)) .leaf) .leaf) .leaf), .regular .leaf .leaf⟩
theorem signed13_0_16 :
    Entry model13_0 (2,true) (3,true) ∧
    Entry model13_0 (3,false) (3,false) :=
  run_pair model13_0 tag13_0_57 tag13_0_66 (by decide +kernel)

def tag13_0_67 : Ticket := ⟨(3,false), (3,true), (.node true (.node true .leaf .leaf) .leaf), (.node true .leaf .leaf), .regular .leaf .leaf⟩
def tag13_0_77 : Ticket := ⟨(3,true), (3,true), (.node true .leaf .leaf), (.node true .leaf .leaf), .regular .leaf .leaf⟩
theorem signed13_0_17 :
    Entry model13_0 (3,false) (3,true) ∧
    Entry model13_0 (3,true) (3,true) :=
  run_pair model13_0 tag13_0_67 tag13_0_77 (by decide +kernel)


end

#print axioms tag13_0_25
#print axioms tag13_0_26
#print axioms signed13_0_9
#print axioms tag13_0_27
#print axioms tag13_0_33
#print axioms signed13_0_10
#print axioms tag13_0_34
#print axioms tag13_0_35
#print axioms signed13_0_11
#print axioms tag13_0_36
#print axioms tag13_0_37
#print axioms signed13_0_12
#print axioms tag13_0_44
#print axioms tag13_0_45
#print axioms signed13_0_13
#print axioms tag13_0_46
#print axioms tag13_0_47
#print axioms signed13_0_14
#print axioms tag13_0_55
#print axioms tag13_0_56
#print axioms signed13_0_15
#print axioms tag13_0_57
#print axioms tag13_0_66
#print axioms signed13_0_16
#print axioms tag13_0_67
#print axioms tag13_0_77
#print axioms signed13_0_17

end KuramotoCore.Round12.SmallSign.Fast
