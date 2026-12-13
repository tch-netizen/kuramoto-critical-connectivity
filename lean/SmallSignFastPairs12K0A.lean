import SmallSignFastTicket
import SmallModel12

namespace KuramotoCore.Round12.SmallSign.Fast
open SmallArc
noncomputable section
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

def tag12_0_00 : Ticket := ⟨(0,false), (0,false), (.node true (.node true (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf) .leaf) (.node false (.node false (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf) .leaf)), (.node true (.node true (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf) .leaf) (.node false (.node false (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf) .leaf)), .regular .leaf .leaf⟩
def tag12_0_01 : Ticket := ⟨(0,false), (0,true), (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf), (.node true (.node false (.node true .leaf .leaf) (.node true (.node true .leaf .leaf) .leaf)) .leaf), .regular .leaf .leaf⟩
theorem signed12_0_0 :
    Entry model12_0 (0,false) (0,false) ∧
    Entry model12_0 (0,false) (0,true) :=
  run_pair model12_0 tag12_0_00 tag12_0_01 (by decide +kernel)

def tag12_0_02 : Ticket := ⟨(0,false), (1,false), .leaf, .leaf, .regular .leaf .leaf⟩
def tag12_0_03 : Ticket := ⟨(0,false), (1,true), .leaf, .leaf, .regular .leaf (.node true (.node true (.node false .leaf (.node false (.node true (.node false .leaf .leaf) .leaf) .leaf)) .leaf) .leaf)⟩
theorem signed12_0_1 :
    Entry model12_0 (0,false) (1,false) ∧
    Entry model12_0 (0,false) (1,true) :=
  run_pair model12_0 tag12_0_02 tag12_0_03 (by decide +kernel)

def tag12_0_04 : Ticket := ⟨(0,false), (2,false), .leaf, .leaf, .plain .leaf⟩
def tag12_0_05 : Ticket := ⟨(0,false), (2,true), .leaf, .leaf, .plain .leaf⟩
theorem signed12_0_2 :
    Entry model12_0 (0,false) (2,false) ∧
    Entry model12_0 (0,false) (2,true) :=
  run_pair model12_0 tag12_0_04 tag12_0_05 (by decide +kernel)

def tag12_0_06 : Ticket := ⟨(0,false), (3,false), .leaf, .leaf, .regular .leaf .leaf⟩
def tag12_0_07 : Ticket := ⟨(0,false), (3,true), .leaf, .leaf, .regular (.node false (.node false (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf) (.node false (.node true .leaf .leaf) .leaf)) .leaf) (.node false (.node false (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf) .leaf)⟩
theorem signed12_0_3 :
    Entry model12_0 (0,false) (3,false) ∧
    Entry model12_0 (0,false) (3,true) :=
  run_pair model12_0 tag12_0_06 tag12_0_07 (by decide +kernel)

def tag12_0_11 : Ticket := ⟨(0,true), (0,true), .leaf, .leaf, .regular .leaf .leaf⟩
def tag12_0_12 : Ticket := ⟨(0,true), (1,false), .leaf, .leaf, .regular (.node true .leaf (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) (.node false (.node false .leaf .leaf) (.node true (.node false .leaf (.node true (.node false .leaf .leaf) .leaf)) .leaf))⟩
theorem signed12_0_4 :
    Entry model12_0 (0,true) (0,true) ∧
    Entry model12_0 (0,true) (1,false) :=
  run_pair model12_0 tag12_0_11 tag12_0_12 (by decide +kernel)

def tag12_0_13 : Ticket := ⟨(0,true), (1,true), .leaf, .leaf, .regular .leaf .leaf⟩
def tag12_0_14 : Ticket := ⟨(0,true), (2,false), .leaf, .leaf, .plain .leaf⟩
theorem signed12_0_5 :
    Entry model12_0 (0,true) (1,true) ∧
    Entry model12_0 (0,true) (2,false) :=
  run_pair model12_0 tag12_0_13 tag12_0_14 (by decide +kernel)

def tag12_0_15 : Ticket := ⟨(0,true), (2,true), .leaf, .leaf, .plain .leaf⟩
def tag12_0_16 : Ticket := ⟨(0,true), (3,false), .leaf, .leaf, .regular (.node false (.node false .leaf (.node false (.node true (.node true .leaf .leaf) .leaf) .leaf)) .leaf) .leaf⟩
theorem signed12_0_6 :
    Entry model12_0 (0,true) (2,true) ∧
    Entry model12_0 (0,true) (3,false) :=
  run_pair model12_0 tag12_0_15 tag12_0_16 (by decide +kernel)

def tag12_0_17 : Ticket := ⟨(0,true), (3,true), .leaf, .leaf, .regular .leaf .leaf⟩
def tag12_0_22 : Ticket := ⟨(1,false), (1,false), (.node true (.node true .leaf .leaf) .leaf), (.node true (.node true .leaf .leaf) .leaf), .regular .leaf .leaf⟩
theorem signed12_0_7 :
    Entry model12_0 (0,true) (3,true) ∧
    Entry model12_0 (1,false) (1,false) :=
  run_pair model12_0 tag12_0_17 tag12_0_22 (by decide +kernel)

def tag12_0_23 : Ticket := ⟨(1,false), (1,true), .leaf, (.node true (.node true .leaf .leaf) .leaf), .regular .leaf .leaf⟩
def tag12_0_24 : Ticket := ⟨(1,false), (2,false), (.node true .leaf .leaf), (.node true .leaf .leaf), .regular .leaf .leaf⟩
theorem signed12_0_8 :
    Entry model12_0 (1,false) (1,true) ∧
    Entry model12_0 (1,false) (2,false) :=
  run_pair model12_0 tag12_0_23 tag12_0_24 (by decide +kernel)


end

#print axioms tag12_0_00
#print axioms tag12_0_01
#print axioms signed12_0_0
#print axioms tag12_0_02
#print axioms tag12_0_03
#print axioms signed12_0_1
#print axioms tag12_0_04
#print axioms tag12_0_05
#print axioms signed12_0_2
#print axioms tag12_0_06
#print axioms tag12_0_07
#print axioms signed12_0_3
#print axioms tag12_0_11
#print axioms tag12_0_12
#print axioms signed12_0_4
#print axioms tag12_0_13
#print axioms tag12_0_14
#print axioms signed12_0_5
#print axioms tag12_0_15
#print axioms tag12_0_16
#print axioms signed12_0_6
#print axioms tag12_0_17
#print axioms tag12_0_22
#print axioms signed12_0_7
#print axioms tag12_0_23
#print axioms tag12_0_24
#print axioms signed12_0_8

end KuramotoCore.Round12.SmallSign.Fast
