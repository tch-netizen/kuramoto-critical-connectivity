import SmallModelReady
import SmallModel10

noncomputable section
namespace KuramotoCore.Round12.SmallArc
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem holds10 : ∀j,bounds10.Holds (corners 2 j) :=
  Bounds.on_corners (by decide +kernel)

theorem ready10_0 : model10_0.Ready bounds10 := by
  refine pack_ready squares10_0 (by decide +kernel) (by decide +kernel) (by norm_num [frame10_0]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem ready10_1 : model10_1.Ready bounds10 := by
  refine pack_ready squares10_1 (by decide +kernel) (by decide +kernel) (by norm_num [frame10_1]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem ready10_2 : model10_2.Ready bounds10 := by
  refine pack_ready squares10_2 (by decide +kernel) (by decide +kernel) starFrame_sum ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · apply pack_star; intro s; cases s <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem ready10_3 : model10_3.Ready bounds10 := by
  refine pack_ready squares10_3 (by decide +kernel) (by decide +kernel) (by norm_num [frame10_3]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem prepared10 : Prepared 2 bounds10 models10 := by
  refine ⟨holds10,?_⟩
  intro j
  fin_cases j
  · exact ready10_0
  · exact ready10_1
  · exact ready10_2
  · exact ready10_3

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.prepared10
