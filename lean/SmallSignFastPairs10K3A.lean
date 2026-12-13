import SmallSignFastTicket
import SmallModel10

namespace KuramotoCore.Round12.SmallSign.Fast
open SmallArc
noncomputable section
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

def tag10_3_00 : Ticket := ⟨(0,false), (0,false), .leaf, .leaf, .regular .leaf .leaf⟩
def tag10_3_01 : Ticket := ⟨(0,false), (0,true), .leaf, .leaf, .regular .leaf .leaf⟩
theorem signed10_3_0 :
    Entry model10_3 (0,false) (0,false) ∧
    Entry model10_3 (0,false) (0,true) :=
  run_pair model10_3 tag10_3_00 tag10_3_01 (by decide +kernel)

def tag10_3_02 : Ticket := ⟨(0,false), (1,false), .leaf, .leaf, .regular .leaf .leaf⟩
def tag10_3_03 : Ticket := ⟨(0,false), (1,true), .leaf, .leaf, .regular (.node false .leaf (.node false .leaf (.node false .leaf (.node true (.node true (.node true (.node false .leaf (.node true (.node true .leaf .leaf) .leaf)) .leaf) .leaf) .leaf)))) (.node false .leaf (.node true (.node true (.node false .leaf (.node true (.node true (.node true (.node false .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf))⟩
theorem signed10_3_1 :
    Entry model10_3 (0,false) (1,false) ∧
    Entry model10_3 (0,false) (1,true) :=
  run_pair model10_3 tag10_3_02 tag10_3_03 (by decide +kernel)

def tag10_3_04 : Ticket := ⟨(0,false), (2,false), .leaf, .leaf, .plain .leaf⟩
def tag10_3_05 : Ticket := ⟨(0,false), (2,true), .leaf, .leaf, .plain .leaf⟩
theorem signed10_3_2 :
    Entry model10_3 (0,false) (2,false) ∧
    Entry model10_3 (0,false) (2,true) :=
  run_pair model10_3 tag10_3_04 tag10_3_05 (by decide +kernel)

def tag10_3_06 : Ticket := ⟨(0,false), (3,false), .leaf, .leaf, .regular .leaf .leaf⟩
def tag10_3_07 : Ticket := ⟨(0,false), (3,true), .leaf, .leaf, .regular (.node false (.node false (.node false .leaf .leaf) (.node true (.node true .leaf .leaf) .leaf)) (.node false (.node false (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) (.node false (.node false (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf) .leaf)⟩
theorem signed10_3_3 :
    Entry model10_3 (0,false) (3,false) ∧
    Entry model10_3 (0,false) (3,true) :=
  run_pair model10_3 tag10_3_06 tag10_3_07 (by decide +kernel)

def tag10_3_11 : Ticket := ⟨(0,true), (0,true), .leaf, .leaf, .regular .leaf .leaf⟩
def tag10_3_12 : Ticket := ⟨(0,true), (1,false), .leaf, .leaf, .regular (.node false (.node false (.node false (.node true .leaf (.node false .leaf .leaf)) .leaf) .leaf) (.node true (.node true (.node true (.node false (.node true .leaf .leaf) (.node true .leaf .leaf)) .leaf) .leaf) .leaf)) (.node false (.node false (.node false .leaf .leaf) .leaf) (.node true (.node true .leaf .leaf) .leaf))⟩
theorem signed10_3_4 :
    Entry model10_3 (0,true) (0,true) ∧
    Entry model10_3 (0,true) (1,false) :=
  run_pair model10_3 tag10_3_11 tag10_3_12 (by decide +kernel)

def tag10_3_13 : Ticket := ⟨(0,true), (1,true), .leaf, .leaf, .regular .leaf .leaf⟩
def tag10_3_14 : Ticket := ⟨(0,true), (2,false), .leaf, .leaf, .plain .leaf⟩
theorem signed10_3_5 :
    Entry model10_3 (0,true) (1,true) ∧
    Entry model10_3 (0,true) (2,false) :=
  run_pair model10_3 tag10_3_13 tag10_3_14 (by decide +kernel)

def tag10_3_15 : Ticket := ⟨(0,true), (2,true), .leaf, .leaf, .plain .leaf⟩
def tag10_3_16 : Ticket := ⟨(0,true), (3,false), (.node false (.node false .leaf .leaf) .leaf), .leaf, .regular (.node true (.node false .leaf (.node true (.node true (.node false .leaf (.node true .leaf .leaf)) .leaf) .leaf)) .leaf) (.node true (.node true (.node true .leaf .leaf) .leaf) .leaf)⟩
theorem signed10_3_6 :
    Entry model10_3 (0,true) (2,true) ∧
    Entry model10_3 (0,true) (3,false) :=
  run_pair model10_3 tag10_3_15 tag10_3_16 (by decide +kernel)

def tag10_3_17 : Ticket := ⟨(0,true), (3,true), .leaf, .leaf, .regular .leaf .leaf⟩
def tag10_3_22 : Ticket := ⟨(1,false), (1,false), .leaf, .leaf, .regular .leaf .leaf⟩
theorem signed10_3_7 :
    Entry model10_3 (0,true) (3,true) ∧
    Entry model10_3 (1,false) (1,false) :=
  run_pair model10_3 tag10_3_17 tag10_3_22 (by decide +kernel)

def tag10_3_23 : Ticket := ⟨(1,false), (1,true), .leaf, .leaf, .regular .leaf .leaf⟩
def tag10_3_24 : Ticket := ⟨(1,false), (2,false), .leaf, .leaf, .regular .leaf .leaf⟩
theorem signed10_3_8 :
    Entry model10_3 (1,false) (1,true) ∧
    Entry model10_3 (1,false) (2,false) :=
  run_pair model10_3 tag10_3_23 tag10_3_24 (by decide +kernel)


end

#print axioms tag10_3_00
#print axioms tag10_3_01
#print axioms signed10_3_0
#print axioms tag10_3_02
#print axioms tag10_3_03
#print axioms signed10_3_1
#print axioms tag10_3_04
#print axioms tag10_3_05
#print axioms signed10_3_2
#print axioms tag10_3_06
#print axioms tag10_3_07
#print axioms signed10_3_3
#print axioms tag10_3_11
#print axioms tag10_3_12
#print axioms signed10_3_4
#print axioms tag10_3_13
#print axioms tag10_3_14
#print axioms signed10_3_5
#print axioms tag10_3_15
#print axioms tag10_3_16
#print axioms signed10_3_6
#print axioms tag10_3_17
#print axioms tag10_3_22
#print axioms signed10_3_7
#print axioms tag10_3_23
#print axioms tag10_3_24
#print axioms signed10_3_8

end KuramotoCore.Round12.SmallSign.Fast
