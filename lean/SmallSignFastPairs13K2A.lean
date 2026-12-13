import SmallSignFastTicket
import SmallModel13

namespace KuramotoCore.Round12.SmallSign.Fast
open SmallArc
noncomputable section
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

def tag13_2_00 : Ticket := ⟨(0,false), (0,false), .leaf, .leaf, .regular .leaf .leaf⟩
def tag13_2_01 : Ticket := ⟨(0,false), (0,true), .leaf, .leaf, .regular .leaf .leaf⟩
theorem signed13_2_0 :
    Entry model13_2 (0,false) (0,false) ∧
    Entry model13_2 (0,false) (0,true) :=
  run_pair model13_2 tag13_2_00 tag13_2_01 (by decide +kernel)

def tag13_2_02 : Ticket := ⟨(0,false), (1,false), .leaf, .leaf, .regular .leaf .leaf⟩
def tag13_2_03 : Ticket := ⟨(0,false), (1,true), .leaf, .leaf, .regular (.node false .leaf (.node true (.node false .leaf .leaf) .leaf)) .leaf⟩
theorem signed13_2_1 :
    Entry model13_2 (0,false) (1,false) ∧
    Entry model13_2 (0,false) (1,true) :=
  run_pair model13_2 tag13_2_02 tag13_2_03 (by decide +kernel)

def tag13_2_04 : Ticket := ⟨(0,false), (2,false), .leaf, .leaf, .plain .leaf⟩
def tag13_2_05 : Ticket := ⟨(0,false), (2,true), .leaf, .leaf, .plain .leaf⟩
theorem signed13_2_2 :
    Entry model13_2 (0,false) (2,false) ∧
    Entry model13_2 (0,false) (2,true) :=
  run_pair model13_2 tag13_2_04 tag13_2_05 (by decide +kernel)

def tag13_2_06 : Ticket := ⟨(0,false), (3,false), .leaf, .leaf, .regular .leaf .leaf⟩
def tag13_2_07 : Ticket := ⟨(0,false), (3,true), .leaf, .leaf, .regular (.node false (.node false (.node true .leaf (.node false (.node false .leaf (.node true .leaf (.node false .leaf .leaf))) .leaf)) .leaf) (.node true (.node false (.node true (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) (.node false (.node false (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf) .leaf)⟩
theorem signed13_2_3 :
    Entry model13_2 (0,false) (3,false) ∧
    Entry model13_2 (0,false) (3,true) :=
  run_pair model13_2 tag13_2_06 tag13_2_07 (by decide +kernel)

def tag13_2_11 : Ticket := ⟨(0,true), (0,true), .leaf, .leaf, .regular .leaf .leaf⟩
def tag13_2_12 : Ticket := ⟨(0,true), (1,false), .leaf, .leaf, .regular (.node true (.node true (.node false .leaf (.node false .leaf (.node false .leaf (.node true (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf)))) .leaf) (.node false (.node false .leaf .leaf) .leaf)) (.node false (.node false (.node false .leaf .leaf) .leaf) (.node true (.node true .leaf .leaf) .leaf))⟩
theorem signed13_2_4 :
    Entry model13_2 (0,true) (0,true) ∧
    Entry model13_2 (0,true) (1,false) :=
  run_pair model13_2 tag13_2_11 tag13_2_12 (by decide +kernel)

def tag13_2_13 : Ticket := ⟨(0,true), (1,true), .leaf, .leaf, .regular .leaf .leaf⟩
def tag13_2_14 : Ticket := ⟨(0,true), (2,false), .leaf, .leaf, .plain .leaf⟩
theorem signed13_2_5 :
    Entry model13_2 (0,true) (1,true) ∧
    Entry model13_2 (0,true) (2,false) :=
  run_pair model13_2 tag13_2_13 tag13_2_14 (by decide +kernel)

def tag13_2_15 : Ticket := ⟨(0,true), (2,true), .leaf, .leaf, .plain .leaf⟩
def tag13_2_16 : Ticket := ⟨(0,true), (3,false), .leaf, .leaf, .regular (.node true (.node true (.node false (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf⟩
theorem signed13_2_6 :
    Entry model13_2 (0,true) (2,true) ∧
    Entry model13_2 (0,true) (3,false) :=
  run_pair model13_2 tag13_2_15 tag13_2_16 (by decide +kernel)

def tag13_2_17 : Ticket := ⟨(0,true), (3,true), .leaf, .leaf, .regular .leaf .leaf⟩
def tag13_2_22 : Ticket := ⟨(1,false), (1,false), .leaf, .leaf, .regular .leaf .leaf⟩
theorem signed13_2_7 :
    Entry model13_2 (0,true) (3,true) ∧
    Entry model13_2 (1,false) (1,false) :=
  run_pair model13_2 tag13_2_17 tag13_2_22 (by decide +kernel)

def tag13_2_23 : Ticket := ⟨(1,false), (1,true), .leaf, .leaf, .regular .leaf .leaf⟩
def tag13_2_24 : Ticket := ⟨(1,false), (2,false), .leaf, .leaf, .regular .leaf .leaf⟩
theorem signed13_2_8 :
    Entry model13_2 (1,false) (1,true) ∧
    Entry model13_2 (1,false) (2,false) :=
  run_pair model13_2 tag13_2_23 tag13_2_24 (by decide +kernel)


end

#print axioms tag13_2_00
#print axioms tag13_2_01
#print axioms signed13_2_0
#print axioms tag13_2_02
#print axioms tag13_2_03
#print axioms signed13_2_1
#print axioms tag13_2_04
#print axioms tag13_2_05
#print axioms signed13_2_2
#print axioms tag13_2_06
#print axioms tag13_2_07
#print axioms signed13_2_3
#print axioms tag13_2_11
#print axioms tag13_2_12
#print axioms signed13_2_4
#print axioms tag13_2_13
#print axioms tag13_2_14
#print axioms signed13_2_5
#print axioms tag13_2_15
#print axioms tag13_2_16
#print axioms signed13_2_6
#print axioms tag13_2_17
#print axioms tag13_2_22
#print axioms signed13_2_7
#print axioms tag13_2_23
#print axioms tag13_2_24
#print axioms signed13_2_8

end KuramotoCore.Round12.SmallSign.Fast
