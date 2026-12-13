import SmallSchurError

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Current (Four)

def SchurData.Cyclic (v : SchurData) :=
  (∀i j, v.M i j=v.M j i) ∧ ∀i,v.M i (i+2)=0

instance (v : SchurData) : Decidable v.Cyclic := by unfold SchurData.Cyclic; infer_instance

def AxisBound (a : AxisData) (v : SchurData) (r : ℝ) :=
  (∀i,v.matrix i i+4/100+3*r≤a.base.a i) ∧
    ∀i,|(-a.base.G i)-v.matrix i (i+1)|≤r

theorem axis_lower {v : SchurData} {a : AxisData} {r : ℝ} (hr : 0≤r)
    (hv : v.Cyclic) (ha : AxisBound a v r) :
    LowerGrid a.base.Gmat v.matrix r := by
  constructor
  · intro i
    rw [Trial.Gmat,if_pos rfl]
    exact ha.1 i
  intro i j hij
  rw [Trial.Gmat,if_neg hij]
  split
  · rename_i h
    rw [←h]
    exact ha.2 i
  · rename_i h
    split
    · rename_i hg
      have he : v.matrix i j=v.matrix j i := by unfold SchurData.matrix; rw [hv.1 i j]
      rw [he,←hg]
      exact ha.2 j
    · rename_i hg
      have hh : ∀u v : Fin 4,u≠v → u+1≠v → v+1≠u → v=u+2 := by decide
      rw [hh i j hij h hg]
      simp [SchurData.matrix,hv.2,hr]

theorem schur_ready {v : SchurData} {c : SchurGram} {a : AxisData} {r : ℝ}
    (h : v.Square c) (hc : v.Cyclic) (hr : 0≤r) (ha : AxisBound a v r) :
    v.Good a := SchurData.good_of_lower h (axis_lower hr hc ha)

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.schur_ready
