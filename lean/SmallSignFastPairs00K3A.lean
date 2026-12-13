import SmallSignFastTicket
import SmallModel00

namespace KuramotoCore.Round12.SmallSign.Fast
open SmallArc
noncomputable section
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

def tag00_3_00 : Ticket := ⟨(0,false), (0,false), .leaf, .leaf, .regular .leaf .leaf⟩
def tag00_3_01 : Ticket := ⟨(0,false), (0,true), (.node false (.node false (.node true .leaf .leaf) (.node true .leaf .leaf)) .leaf), (.node true (.node true .leaf .leaf) .leaf), .regular .leaf .leaf⟩
theorem signed00_3_0 :
    Entry model00_3 (0,false) (0,false) ∧
    Entry model00_3 (0,false) (0,true) :=
  run_pair model00_3 tag00_3_00 tag00_3_01 (by decide +kernel)

def tag00_3_02 : Ticket := ⟨(0,false), (1,false), .leaf, .leaf, .regular .leaf .leaf⟩
def tag00_3_03 : Ticket := ⟨(0,false), (1,true), .leaf, .leaf, .regular (.node false .leaf (.node false .leaf (.node true (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf))) (.node true (.node false .leaf (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf)) .leaf)⟩
theorem signed00_3_1 :
    Entry model00_3 (0,false) (1,false) ∧
    Entry model00_3 (0,false) (1,true) :=
  run_pair model00_3 tag00_3_02 tag00_3_03 (by decide +kernel)

def tag00_3_04 : Ticket := ⟨(0,false), (2,false), .leaf, .leaf, .plain .leaf⟩
def tag00_3_05 : Ticket := ⟨(0,false), (2,true), .leaf, .leaf, .plain .leaf⟩
theorem signed00_3_2 :
    Entry model00_3 (0,false) (2,false) ∧
    Entry model00_3 (0,false) (2,true) :=
  run_pair model00_3 tag00_3_04 tag00_3_05 (by decide +kernel)

def tag00_3_06 : Ticket := ⟨(0,false), (3,false), .leaf, .leaf, .regular .leaf .leaf⟩
def tag00_3_07 : Ticket := ⟨(0,false), (3,true), .leaf, .leaf, .regular (.node false (.node false (.node false .leaf .leaf) .leaf) (.node true (.node true (.node false (.node true .leaf .leaf) .leaf) .leaf) .leaf)) (.node false (.node false (.node false .leaf .leaf) .leaf) (.node true (.node true .leaf .leaf) .leaf))⟩
theorem signed00_3_3 :
    Entry model00_3 (0,false) (3,false) ∧
    Entry model00_3 (0,false) (3,true) :=
  run_pair model00_3 tag00_3_06 tag00_3_07 (by decide +kernel)

def tag00_3_11 : Ticket := ⟨(0,true), (0,true), (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf), (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf), .regular .leaf .leaf⟩
def tag00_3_12 : Ticket := ⟨(0,true), (1,false), .leaf, .leaf, .regular (.node false (.node false (.node false (.node true .leaf .leaf) .leaf) .leaf) (.node true (.node true (.node false .leaf (.node true (.node false .leaf .leaf) .leaf)) .leaf) .leaf)) (.node false (.node false (.node false .leaf .leaf) .leaf) (.node true (.node true .leaf .leaf) .leaf))⟩
theorem signed00_3_4 :
    Entry model00_3 (0,true) (0,true) ∧
    Entry model00_3 (0,true) (1,false) :=
  run_pair model00_3 tag00_3_11 tag00_3_12 (by decide +kernel)

def tag00_3_13 : Ticket := ⟨(0,true), (1,true), .leaf, .leaf, .regular .leaf .leaf⟩
def tag00_3_14 : Ticket := ⟨(0,true), (2,false), .leaf, .leaf, .plain .leaf⟩
theorem signed00_3_5 :
    Entry model00_3 (0,true) (1,true) ∧
    Entry model00_3 (0,true) (2,false) :=
  run_pair model00_3 tag00_3_13 tag00_3_14 (by decide +kernel)

def tag00_3_15 : Ticket := ⟨(0,true), (2,true), .leaf, .leaf, .plain .leaf⟩
def tag00_3_16 : Ticket := ⟨(0,true), (3,false), .leaf, .leaf, .regular (.node true (.node false (.node false .leaf (.node true (.node false .leaf .leaf) .leaf)) .leaf) .leaf) .leaf⟩
theorem signed00_3_6 :
    Entry model00_3 (0,true) (2,true) ∧
    Entry model00_3 (0,true) (3,false) :=
  run_pair model00_3 tag00_3_15 tag00_3_16 (by decide +kernel)

def tag00_3_17 : Ticket := ⟨(0,true), (3,true), .leaf, .leaf, .regular .leaf .leaf⟩
def tag00_3_22 : Ticket := ⟨(1,false), (1,false), (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf), (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf), .regular .leaf .leaf⟩
theorem signed00_3_7 :
    Entry model00_3 (0,true) (3,true) ∧
    Entry model00_3 (1,false) (1,false) :=
  run_pair model00_3 tag00_3_17 tag00_3_22 (by decide +kernel)

def tag00_3_23 : Ticket := ⟨(1,false), (1,true), (.node true (.node true .leaf .leaf) .leaf), (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf), .regular .leaf .leaf⟩
def tag00_3_24 : Ticket := ⟨(1,false), (2,false), .leaf, .leaf, .regular .leaf .leaf⟩
theorem signed00_3_8 :
    Entry model00_3 (1,false) (1,true) ∧
    Entry model00_3 (1,false) (2,false) :=
  run_pair model00_3 tag00_3_23 tag00_3_24 (by decide +kernel)


end

#print axioms tag00_3_00
#print axioms tag00_3_01
#print axioms signed00_3_0
#print axioms tag00_3_02
#print axioms tag00_3_03
#print axioms signed00_3_1
#print axioms tag00_3_04
#print axioms tag00_3_05
#print axioms signed00_3_2
#print axioms tag00_3_06
#print axioms tag00_3_07
#print axioms signed00_3_3
#print axioms tag00_3_11
#print axioms tag00_3_12
#print axioms signed00_3_4
#print axioms tag00_3_13
#print axioms tag00_3_14
#print axioms signed00_3_5
#print axioms tag00_3_15
#print axioms tag00_3_16
#print axioms signed00_3_6
#print axioms tag00_3_17
#print axioms tag00_3_22
#print axioms signed00_3_7
#print axioms tag00_3_23
#print axioms tag00_3_24
#print axioms signed00_3_8

end KuramotoCore.Round12.SmallSign.Fast
