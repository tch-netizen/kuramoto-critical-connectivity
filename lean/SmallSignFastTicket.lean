import SmallSignFastPass
import SmallSignFastAtlas

namespace KuramotoCore.Round12.SmallSign
namespace Fast
open SmallArc
noncomputable section

inductive Top where
  | plain (t : Cert)
  | regular (t u : Cert)
  | special (t u : Cert)

structure Ticket where
  i : Tag
  j : Tag
  t : Cert
  u : Cert
  top : Top

def runTop (a : Model) (i j : Tag) (top : Top) : Bool :=
  let l := a.pairTerms i j true
  match top with
  | .plain t => pass .plain l 0 t
  | .regular t u =>
      decide (j.1-i.1 ≠ 2) && pass .forward l 2 t && pass .reverse l 2 u
  | .special t u =>
      decide (j.1-i.1 ≠ 2 ∧ i.1=0 ∧ (j.1=1 ∨ j.1=3) ∧ i.2≠j.2 ∧ a.taper 0=true) &&
      passCritical l ((2*width)^2*starSteep) iwCoeff t && pass .reverse l 2 u

def run (a : Model) (z : Ticket) : Bool :=
  let l := a.pairTerms z.i z.j false
  pass .forward l 4 z.t && pass .reverse l 4 z.u && runTop a z.i z.j z.top

theorem run_sound {a : Model} {z : Ticket} (h : run a z) : Entry a z.i z.j := by
  simp only [run,Bool.and_eq_true] at h
  refine ⟨⟨z.t,z.u,passed h.1.1,passed h.1.2⟩,?_⟩
  have ht := h.2
  generalize z.top=q at ht
  cases q with
  | plain t => exact Or.inl ⟨t,passed ht⟩
  | regular t u =>
    simp only [runTop,Bool.and_eq_true,decide_eq_true_eq] at ht
    exact Or.inr (Or.inl ⟨ht.1.1,t,u,passed ht.1.2,passed ht.2⟩)
  | special t u =>
    simp only [runTop,Bool.and_eq_true,decide_eq_true_eq] at ht
    obtain ⟨⟨⟨h₀,h₁,h₂,h₃,h₄⟩,h₅⟩,h₆⟩ := ht
    exact Or.inr (Or.inr ⟨h₀,h₁,h₂,h₃,h₄,t,u,critical_passed h₅,passed h₆⟩)

theorem run_pair (a : Model) (p q : Ticket) (h : run a p && run a q) :
    Entry a p.i p.j ∧ Entry a q.i q.j := by
  rw [Bool.and_eq_true] at h
  exact ⟨run_sound h.1,run_sound h.2⟩

theorem run_triple (a : Model) (p q r : Ticket) (h : run a p && run a q && run a r) :
    Entry a p.i p.j ∧ Entry a q.i q.j ∧ Entry a r.i r.j := by
  simp only [Bool.and_eq_true] at h
  exact ⟨run_sound h.1.1,run_sound h.1.2,run_sound h.2⟩

theorem assemble {a : Model}
    (h00 : Entry a (0,false) (0,false))
    (h01 : Entry a (0,false) (0,true))
    (h02 : Entry a (0,false) (1,false))
    (h03 : Entry a (0,false) (1,true))
    (h04 : Entry a (0,false) (2,false))
    (h05 : Entry a (0,false) (2,true))
    (h06 : Entry a (0,false) (3,false))
    (h07 : Entry a (0,false) (3,true))
    (h11 : Entry a (0,true) (0,true))
    (h12 : Entry a (0,true) (1,false))
    (h13 : Entry a (0,true) (1,true))
    (h14 : Entry a (0,true) (2,false))
    (h15 : Entry a (0,true) (2,true))
    (h16 : Entry a (0,true) (3,false))
    (h17 : Entry a (0,true) (3,true))
    (h22 : Entry a (1,false) (1,false))
    (h23 : Entry a (1,false) (1,true))
    (h24 : Entry a (1,false) (2,false))
    (h25 : Entry a (1,false) (2,true))
    (h26 : Entry a (1,false) (3,false))
    (h27 : Entry a (1,false) (3,true))
    (h33 : Entry a (1,true) (1,true))
    (h34 : Entry a (1,true) (2,false))
    (h35 : Entry a (1,true) (2,true))
    (h36 : Entry a (1,true) (3,false))
    (h37 : Entry a (1,true) (3,true))
    (h44 : Entry a (2,false) (2,false))
    (h45 : Entry a (2,false) (2,true))
    (h46 : Entry a (2,false) (3,false))
    (h47 : Entry a (2,false) (3,true))
    (h55 : Entry a (2,true) (2,true))
    (h56 : Entry a (2,true) (3,false))
    (h57 : Entry a (2,true) (3,true))
    (h66 : Entry a (3,false) (3,false))
    (h67 : Entry a (3,false) (3,true))
    (h77 : Entry a (3,true) (3,true))
    : Atlas a := by
  rintro ⟨i,si⟩ ⟨j,sj⟩
  fin_cases i <;> cases si <;> fin_cases j <;> cases sj
  · exact Or.inl h00
  · exact Or.inl h01
  · exact Or.inl h02
  · exact Or.inl h03
  · exact Or.inl h04
  · exact Or.inl h05
  · exact Or.inl h06
  · exact Or.inl h07
  · exact Or.inr h01
  · exact Or.inl h11
  · exact Or.inl h12
  · exact Or.inl h13
  · exact Or.inl h14
  · exact Or.inl h15
  · exact Or.inl h16
  · exact Or.inl h17
  · exact Or.inr h02
  · exact Or.inr h12
  · exact Or.inl h22
  · exact Or.inl h23
  · exact Or.inl h24
  · exact Or.inl h25
  · exact Or.inl h26
  · exact Or.inl h27
  · exact Or.inr h03
  · exact Or.inr h13
  · exact Or.inr h23
  · exact Or.inl h33
  · exact Or.inl h34
  · exact Or.inl h35
  · exact Or.inl h36
  · exact Or.inl h37
  · exact Or.inr h04
  · exact Or.inr h14
  · exact Or.inr h24
  · exact Or.inr h34
  · exact Or.inl h44
  · exact Or.inl h45
  · exact Or.inl h46
  · exact Or.inl h47
  · exact Or.inr h05
  · exact Or.inr h15
  · exact Or.inr h25
  · exact Or.inr h35
  · exact Or.inr h45
  · exact Or.inl h55
  · exact Or.inl h56
  · exact Or.inl h57
  · exact Or.inr h06
  · exact Or.inr h16
  · exact Or.inr h26
  · exact Or.inr h36
  · exact Or.inr h46
  · exact Or.inr h56
  · exact Or.inl h66
  · exact Or.inl h67
  · exact Or.inr h07
  · exact Or.inr h17
  · exact Or.inr h27
  · exact Or.inr h37
  · exact Or.inr h47
  · exact Or.inr h57
  · exact Or.inr h67
  · exact Or.inl h77

end

#print axioms Top
#print axioms Ticket
#print axioms runTop
#print axioms run
#print axioms run_sound
#print axioms run_pair
#print axioms run_triple
#print axioms assemble

end Fast
end KuramotoCore.Round12.SmallSign
