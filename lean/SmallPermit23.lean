import SmallModelReady
import SmallModel23

noncomputable section
namespace KuramotoCore.Round12.SmallArc
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem holds23 : ∀j,bounds23.Holds (corners 7 j) :=
  Bounds.on_corners (by decide +kernel)

theorem ready23_0 : model23_0.Ready bounds23 := by
  refine pack_ready squares23_0 (by decide +kernel) (by decide +kernel) (by norm_num [frame23_0]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem ready23_1 : model23_1.Ready bounds23 := by
  refine pack_ready squares23_1 (by decide +kernel) (by decide +kernel) (by norm_num [frame23_1]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem ready23_2 : model23_2.Ready bounds23 := by
  refine pack_ready squares23_2 (by decide +kernel) (by decide +kernel) (by norm_num [frame23_2]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem ready23_3 : model23_3.Ready bounds23 := by
  refine pack_ready squares23_3 (by decide +kernel) (by decide +kernel) (by norm_num [frame23_3]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem prepared23 : Prepared 7 bounds23 models23 := by
  refine ⟨holds23,?_⟩
  intro j
  fin_cases j
  · exact ready23_0
  · exact ready23_1
  · exact ready23_2
  · exact ready23_3

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.prepared23
