import SmallSignFastTicket
import SmallModel11

namespace KuramotoCore.Round12.SmallSign.Fast
open SmallArc
noncomputable section
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

def tag11_2_25 : Ticket := ⟨(1,false), (2,true), .leaf, .leaf, .regular (.node false (.node false .leaf (.node true (.node true (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)⟩
def tag11_2_26 : Ticket := ⟨(1,false), (3,false), (.node true .leaf .leaf), (.node true .leaf .leaf), .plain .leaf⟩
theorem signed11_2_9 :
    Entry model11_2 (1,false) (2,true) ∧
    Entry model11_2 (1,false) (3,false) :=
  run_pair model11_2 tag11_2_25 tag11_2_26 (by decide +kernel)

def tag11_2_27 : Ticket := ⟨(1,false), (3,true), .leaf, (.node true .leaf .leaf), .plain .leaf⟩
def tag11_2_33 : Ticket := ⟨(1,true), (1,true), .leaf, .leaf, .regular .leaf .leaf⟩
theorem signed11_2_10 :
    Entry model11_2 (1,false) (3,true) ∧
    Entry model11_2 (1,true) (1,true) :=
  run_pair model11_2 tag11_2_27 tag11_2_33 (by decide +kernel)

def tag11_2_34 : Ticket := ⟨(1,true), (2,false), .leaf, .leaf, .regular (.node false (.node true .leaf (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) (.node true (.node true (.node true (.node false (.node true .leaf .leaf) (.node true .leaf .leaf)) .leaf) .leaf) .leaf)) (.node false (.node false (.node false (.node true .leaf .leaf) (.node true .leaf .leaf)) .leaf) (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf))⟩
def tag11_2_35 : Ticket := ⟨(1,true), (2,true), .leaf, .leaf, .regular .leaf .leaf⟩
theorem signed11_2_11 :
    Entry model11_2 (1,true) (2,false) ∧
    Entry model11_2 (1,true) (2,true) :=
  run_pair model11_2 tag11_2_34 tag11_2_35 (by decide +kernel)

def tag11_2_36 : Ticket := ⟨(1,true), (3,false), (.node true (.node true (.node true (.node false (.node true .leaf .leaf) (.node true (.node true .leaf .leaf) .leaf)) .leaf) .leaf) .leaf), (.node true (.node true (.node true (.node false .leaf (.node true (.node true .leaf .leaf) .leaf)) .leaf) .leaf) .leaf), .plain .leaf⟩
def tag11_2_37 : Ticket := ⟨(1,true), (3,true), (.node true (.node true .leaf .leaf) .leaf), (.node true (.node true .leaf .leaf) .leaf), .plain .leaf⟩
theorem signed11_2_12 :
    Entry model11_2 (1,true) (3,false) ∧
    Entry model11_2 (1,true) (3,true) :=
  run_pair model11_2 tag11_2_36 tag11_2_37 (by decide +kernel)

def tag11_2_44 : Ticket := ⟨(2,false), (2,false), .leaf, .leaf, .regular .leaf .leaf⟩
def tag11_2_45 : Ticket := ⟨(2,false), (2,true), .leaf, .leaf, .regular .leaf .leaf⟩
theorem signed11_2_13 :
    Entry model11_2 (2,false) (2,false) ∧
    Entry model11_2 (2,false) (2,true) :=
  run_pair model11_2 tag11_2_44 tag11_2_45 (by decide +kernel)

def tag11_2_46 : Ticket := ⟨(2,false), (3,false), .leaf, .leaf, .regular .leaf .leaf⟩
def tag11_2_47 : Ticket := ⟨(2,false), (3,true), .leaf, .leaf, .regular (.node false (.node true (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf) (.node false (.node false .leaf .leaf) .leaf)) (.node true (.node true (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf) .leaf) .leaf)) (.node true (.node true (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf) .leaf) .leaf)⟩
theorem signed11_2_14 :
    Entry model11_2 (2,false) (3,false) ∧
    Entry model11_2 (2,false) (3,true) :=
  run_pair model11_2 tag11_2_46 tag11_2_47 (by decide +kernel)

def tag11_2_55 : Ticket := ⟨(2,true), (2,true), .leaf, .leaf, .regular .leaf .leaf⟩
def tag11_2_56 : Ticket := ⟨(2,true), (3,false), .leaf, .leaf, .regular (.node false (.node false (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf) .leaf) (.node false (.node false (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf) (.node true (.node true (.node true (.node false (.node true .leaf .leaf) (.node true .leaf .leaf)) .leaf) .leaf) .leaf))⟩
theorem signed11_2_15 :
    Entry model11_2 (2,true) (2,true) ∧
    Entry model11_2 (2,true) (3,false) :=
  run_pair model11_2 tag11_2_55 tag11_2_56 (by decide +kernel)

def tag11_2_57 : Ticket := ⟨(2,true), (3,true), .leaf, .leaf, .regular .leaf .leaf⟩
def tag11_2_66 : Ticket := ⟨(3,false), (3,false), .leaf, .leaf, .regular .leaf .leaf⟩
theorem signed11_2_16 :
    Entry model11_2 (2,true) (3,true) ∧
    Entry model11_2 (3,false) (3,false) :=
  run_pair model11_2 tag11_2_57 tag11_2_66 (by decide +kernel)

def tag11_2_67 : Ticket := ⟨(3,false), (3,true), .leaf, .leaf, .regular .leaf .leaf⟩
def tag11_2_77 : Ticket := ⟨(3,true), (3,true), .leaf, .leaf, .regular .leaf .leaf⟩
theorem signed11_2_17 :
    Entry model11_2 (3,false) (3,true) ∧
    Entry model11_2 (3,true) (3,true) :=
  run_pair model11_2 tag11_2_67 tag11_2_77 (by decide +kernel)


end

#print axioms tag11_2_25
#print axioms tag11_2_26
#print axioms signed11_2_9
#print axioms tag11_2_27
#print axioms tag11_2_33
#print axioms signed11_2_10
#print axioms tag11_2_34
#print axioms tag11_2_35
#print axioms signed11_2_11
#print axioms tag11_2_36
#print axioms tag11_2_37
#print axioms signed11_2_12
#print axioms tag11_2_44
#print axioms tag11_2_45
#print axioms signed11_2_13
#print axioms tag11_2_46
#print axioms tag11_2_47
#print axioms signed11_2_14
#print axioms tag11_2_55
#print axioms tag11_2_56
#print axioms signed11_2_15
#print axioms tag11_2_57
#print axioms tag11_2_66
#print axioms signed11_2_16
#print axioms tag11_2_67
#print axioms tag11_2_77
#print axioms signed11_2_17

end KuramotoCore.Round12.SmallSign.Fast
