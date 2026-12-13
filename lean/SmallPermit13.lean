import SmallModelReady
import SmallModel13

noncomputable section
namespace KuramotoCore.Round12.SmallArc
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem holds13 : ∀j,bounds13.Holds (corners 5 j) :=
  Bounds.on_corners (by decide +kernel)

theorem ready13_0 : model13_0.Ready bounds13 := by
  refine pack_ready squares13_0 (by decide +kernel) (by decide +kernel) (by norm_num [frame13_0]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem ready13_1 : model13_1.Ready bounds13 := by
  refine pack_ready squares13_1 (by decide +kernel) (by decide +kernel) (by norm_num [frame13_1]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem ready13_2 : model13_2.Ready bounds13 := by
  refine pack_ready squares13_2 (by decide +kernel) (by decide +kernel) (by norm_num [frame13_2]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem ready13_3 : model13_3.Ready bounds13 := by
  refine pack_ready squares13_3 (by decide +kernel) (by decide +kernel) (by norm_num [frame13_3]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem prepared13 : Prepared 5 bounds13 models13 := by
  refine ⟨holds13,?_⟩
  intro j
  fin_cases j
  · exact ready13_0
  · exact ready13_1
  · exact ready13_2
  · exact ready13_3

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.prepared13
