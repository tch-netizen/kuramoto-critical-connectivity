import SmallSignFastTicket
import SmallModel25

namespace KuramotoCore.Round12.SmallSign.Fast
open SmallArc
noncomputable section
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

def tag25_1_25 : Ticket := ⟨(1,false), (2,true), .leaf, .leaf, .regular .leaf (.node true (.node true (.node false (.node false .leaf (.node true .leaf .leaf)) (.node false (.node true .leaf .leaf) .leaf)) .leaf) .leaf)⟩
def tag25_1_26 : Ticket := ⟨(1,false), (3,false), .leaf, .leaf, .plain .leaf⟩
theorem signed25_1_9 :
    Entry model25_1 (1,false) (2,true) ∧
    Entry model25_1 (1,false) (3,false) :=
  run_pair model25_1 tag25_1_25 tag25_1_26 (by decide +kernel)

def tag25_1_27 : Ticket := ⟨(1,false), (3,true), (.node true .leaf .leaf), (.node true .leaf .leaf), .plain .leaf⟩
def tag25_1_33 : Ticket := ⟨(1,true), (1,true), .leaf, .leaf, .regular .leaf .leaf⟩
theorem signed25_1_10 :
    Entry model25_1 (1,false) (3,true) ∧
    Entry model25_1 (1,true) (1,true) :=
  run_pair model25_1 tag25_1_27 tag25_1_33 (by decide +kernel)

def tag25_1_34 : Ticket := ⟨(1,true), (2,false), .leaf, .leaf, .regular (.node false (.node false (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf) (.node true (.node false .leaf .leaf) .leaf)) (.node false (.node false (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf) (.node true .leaf .leaf))⟩
def tag25_1_35 : Ticket := ⟨(1,true), (2,true), .leaf, .leaf, .regular .leaf .leaf⟩
theorem signed25_1_11 :
    Entry model25_1 (1,true) (2,false) ∧
    Entry model25_1 (1,true) (2,true) :=
  run_pair model25_1 tag25_1_34 tag25_1_35 (by decide +kernel)

def tag25_1_36 : Ticket := ⟨(1,true), (3,false), .leaf, .leaf, .plain .leaf⟩
def tag25_1_37 : Ticket := ⟨(1,true), (3,true), (.node true (.node true (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf) .leaf) .leaf), (.node true (.node true (.node true (.node false (.node true .leaf .leaf) (.node true .leaf .leaf)) .leaf) .leaf) .leaf), .plain .leaf⟩
theorem signed25_1_12 :
    Entry model25_1 (1,true) (3,false) ∧
    Entry model25_1 (1,true) (3,true) :=
  run_pair model25_1 tag25_1_36 tag25_1_37 (by decide +kernel)

def tag25_1_44 : Ticket := ⟨(2,false), (2,false), .leaf, .leaf, .regular .leaf .leaf⟩
def tag25_1_45 : Ticket := ⟨(2,false), (2,true), .leaf, .leaf, .regular .leaf .leaf⟩
theorem signed25_1_13 :
    Entry model25_1 (2,false) (2,false) ∧
    Entry model25_1 (2,false) (2,true) :=
  run_pair model25_1 tag25_1_44 tag25_1_45 (by decide +kernel)

def tag25_1_46 : Ticket := ⟨(2,false), (3,false), .leaf, .leaf, .regular .leaf .leaf⟩
def tag25_1_47 : Ticket := ⟨(2,false), (3,true), .leaf, .leaf, .regular (.node true (.node true (.node true (.node false (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) (.node true .leaf .leaf)⟩
theorem signed25_1_14 :
    Entry model25_1 (2,false) (3,false) ∧
    Entry model25_1 (2,false) (3,true) :=
  run_pair model25_1 tag25_1_46 tag25_1_47 (by decide +kernel)

def tag25_1_55 : Ticket := ⟨(2,true), (2,true), .leaf, .leaf, .regular .leaf .leaf⟩
def tag25_1_56 : Ticket := ⟨(2,true), (3,false), .leaf, .leaf, .regular (.node false (.node false (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf) (.node true .leaf .leaf)) (.node false (.node false (.node true .leaf (.node false (.node false .leaf .leaf) .leaf)) (.node true (.node true (.node true (.node false (.node true .leaf .leaf) (.node true .leaf .leaf)) .leaf) .leaf) .leaf)) (.node true .leaf .leaf))⟩
theorem signed25_1_15 :
    Entry model25_1 (2,true) (2,true) ∧
    Entry model25_1 (2,true) (3,false) :=
  run_pair model25_1 tag25_1_55 tag25_1_56 (by decide +kernel)

def tag25_1_57 : Ticket := ⟨(2,true), (3,true), .leaf, .leaf, .regular .leaf .leaf⟩
def tag25_1_66 : Ticket := ⟨(3,false), (3,false), .leaf, .leaf, .regular .leaf .leaf⟩
theorem signed25_1_16 :
    Entry model25_1 (2,true) (3,true) ∧
    Entry model25_1 (3,false) (3,false) :=
  run_pair model25_1 tag25_1_57 tag25_1_66 (by decide +kernel)

def tag25_1_67 : Ticket := ⟨(3,false), (3,true), .leaf, .leaf, .regular .leaf .leaf⟩
def tag25_1_77 : Ticket := ⟨(3,true), (3,true), .leaf, .leaf, .regular .leaf .leaf⟩
theorem signed25_1_17 :
    Entry model25_1 (3,false) (3,true) ∧
    Entry model25_1 (3,true) (3,true) :=
  run_pair model25_1 tag25_1_67 tag25_1_77 (by decide +kernel)


end

#print axioms tag25_1_25
#print axioms tag25_1_26
#print axioms signed25_1_9
#print axioms tag25_1_27
#print axioms tag25_1_33
#print axioms signed25_1_10
#print axioms tag25_1_34
#print axioms tag25_1_35
#print axioms signed25_1_11
#print axioms tag25_1_36
#print axioms tag25_1_37
#print axioms signed25_1_12
#print axioms tag25_1_44
#print axioms tag25_1_45
#print axioms signed25_1_13
#print axioms tag25_1_46
#print axioms tag25_1_47
#print axioms signed25_1_14
#print axioms tag25_1_55
#print axioms tag25_1_56
#print axioms signed25_1_15
#print axioms tag25_1_57
#print axioms tag25_1_66
#print axioms signed25_1_16
#print axioms tag25_1_67
#print axioms tag25_1_77
#print axioms signed25_1_17

end KuramotoCore.Round12.SmallSign.Fast
