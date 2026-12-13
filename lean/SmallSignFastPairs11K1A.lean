import SmallSignFastTicket
import SmallModel11

namespace KuramotoCore.Round12.SmallSign.Fast
open SmallArc
noncomputable section
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

def tag11_1_00 : Ticket := ⟨(0,false), (0,false), (.node true (.node true (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf) .leaf) (.node false .leaf .leaf)), (.node true (.node true (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf) .leaf) (.node false .leaf .leaf)), .regular .leaf .leaf⟩
def tag11_1_01 : Ticket := ⟨(0,false), (0,true), (.node false (.node false (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) (.node true (.node true .leaf .leaf) .leaf)) (.node true (.node true .leaf .leaf) .leaf)), (.node true (.node false (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf), .regular .leaf .leaf⟩
theorem signed11_1_0 :
    Entry model11_1 (0,false) (0,false) ∧
    Entry model11_1 (0,false) (0,true) :=
  run_pair model11_1 tag11_1_00 tag11_1_01 (by decide +kernel)

def tag11_1_02 : Ticket := ⟨(0,false), (1,false), .leaf, .leaf, .regular .leaf .leaf⟩
def tag11_1_03 : Ticket := ⟨(0,false), (1,true), .leaf, .leaf, .regular (.node false .leaf (.node true (.node true .leaf .leaf) .leaf)) (.node false .leaf (.node true (.node true .leaf .leaf) .leaf))⟩
theorem signed11_1_1 :
    Entry model11_1 (0,false) (1,false) ∧
    Entry model11_1 (0,false) (1,true) :=
  run_pair model11_1 tag11_1_02 tag11_1_03 (by decide +kernel)

def tag11_1_04 : Ticket := ⟨(0,false), (2,false), .leaf, .leaf, .plain .leaf⟩
def tag11_1_05 : Ticket := ⟨(0,false), (2,true), .leaf, .leaf, .plain .leaf⟩
theorem signed11_1_2 :
    Entry model11_1 (0,false) (2,false) ∧
    Entry model11_1 (0,false) (2,true) :=
  run_pair model11_1 tag11_1_04 tag11_1_05 (by decide +kernel)

def tag11_1_06 : Ticket := ⟨(0,false), (3,false), .leaf, .leaf, .regular .leaf .leaf⟩
def tag11_1_07 : Ticket := ⟨(0,false), (3,true), .leaf, .leaf, .regular (.node false (.node true .leaf (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf)) (.node true (.node true (.node true (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf) .leaf) .leaf)) (.node true .leaf (.node false (.node false (.node false .leaf .leaf) .leaf) .leaf))⟩
theorem signed11_1_3 :
    Entry model11_1 (0,false) (3,false) ∧
    Entry model11_1 (0,false) (3,true) :=
  run_pair model11_1 tag11_1_06 tag11_1_07 (by decide +kernel)

def tag11_1_11 : Ticket := ⟨(0,true), (0,true), (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf), (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf), .regular .leaf .leaf⟩
def tag11_1_12 : Ticket := ⟨(0,true), (1,false), .leaf, .leaf, .regular (.node false (.node false (.node false .leaf .leaf) .leaf) (.node false .leaf (.node true (.node true (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf) .leaf) .leaf))) (.node false .leaf (.node false .leaf (.node true (.node false .leaf (.node true (.node true .leaf .leaf) .leaf)) .leaf)))⟩
theorem signed11_1_4 :
    Entry model11_1 (0,true) (0,true) ∧
    Entry model11_1 (0,true) (1,false) :=
  run_pair model11_1 tag11_1_11 tag11_1_12 (by decide +kernel)

def tag11_1_13 : Ticket := ⟨(0,true), (1,true), .leaf, .leaf, .regular .leaf .leaf⟩
def tag11_1_14 : Ticket := ⟨(0,true), (2,false), .leaf, .leaf, .plain .leaf⟩
theorem signed11_1_5 :
    Entry model11_1 (0,true) (1,true) ∧
    Entry model11_1 (0,true) (2,false) :=
  run_pair model11_1 tag11_1_13 tag11_1_14 (by decide +kernel)

def tag11_1_15 : Ticket := ⟨(0,true), (2,true), .leaf, .leaf, .plain .leaf⟩
def tag11_1_16 : Ticket := ⟨(0,true), (3,false), .leaf, .leaf, .regular (.node false (.node false .leaf (.node true (.node false (.node true .leaf .leaf) .leaf) .leaf)) .leaf) .leaf⟩
theorem signed11_1_6 :
    Entry model11_1 (0,true) (2,true) ∧
    Entry model11_1 (0,true) (3,false) :=
  run_pair model11_1 tag11_1_15 tag11_1_16 (by decide +kernel)

def tag11_1_17 : Ticket := ⟨(0,true), (3,true), .leaf, .leaf, .regular .leaf .leaf⟩
def tag11_1_22 : Ticket := ⟨(1,false), (1,false), .leaf, .leaf, .regular .leaf .leaf⟩
theorem signed11_1_7 :
    Entry model11_1 (0,true) (3,true) ∧
    Entry model11_1 (1,false) (1,false) :=
  run_pair model11_1 tag11_1_17 tag11_1_22 (by decide +kernel)

def tag11_1_23 : Ticket := ⟨(1,false), (1,true), .leaf, .leaf, .regular .leaf .leaf⟩
def tag11_1_24 : Ticket := ⟨(1,false), (2,false), .leaf, .leaf, .regular .leaf .leaf⟩
theorem signed11_1_8 :
    Entry model11_1 (1,false) (1,true) ∧
    Entry model11_1 (1,false) (2,false) :=
  run_pair model11_1 tag11_1_23 tag11_1_24 (by decide +kernel)


end

#print axioms tag11_1_00
#print axioms tag11_1_01
#print axioms signed11_1_0
#print axioms tag11_1_02
#print axioms tag11_1_03
#print axioms signed11_1_1
#print axioms tag11_1_04
#print axioms tag11_1_05
#print axioms signed11_1_2
#print axioms tag11_1_06
#print axioms tag11_1_07
#print axioms signed11_1_3
#print axioms tag11_1_11
#print axioms tag11_1_12
#print axioms signed11_1_4
#print axioms tag11_1_13
#print axioms tag11_1_14
#print axioms signed11_1_5
#print axioms tag11_1_15
#print axioms tag11_1_16
#print axioms signed11_1_6
#print axioms tag11_1_17
#print axioms tag11_1_22
#print axioms signed11_1_7
#print axioms tag11_1_23
#print axioms tag11_1_24
#print axioms signed11_1_8

end KuramotoCore.Round12.SmallSign.Fast
