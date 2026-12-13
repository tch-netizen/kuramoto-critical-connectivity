import SmallModelReady
import SmallModel27

noncomputable section
namespace KuramotoCore.Round12.SmallArc
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem holds27 : ∀j,bounds27.Holds (corners 11 j) :=
  Bounds.on_corners (by decide +kernel)

theorem ready27_0 : model27_0.Ready bounds27 := by
  refine pack_ready squares27_0 (by decide +kernel) (by decide +kernel) (by norm_num [frame27_0]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem ready27_1 : model27_1.Ready bounds27 := by
  refine pack_ready squares27_1 (by decide +kernel) (by decide +kernel) (by norm_num [frame27_1]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem ready27_2 : model27_2.Ready bounds27 := by
  refine pack_ready squares27_2 (by decide +kernel) (by decide +kernel) (by norm_num [frame27_2]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem ready27_3 : model27_3.Ready bounds27 := by
  refine pack_ready squares27_3 (by decide +kernel) (by decide +kernel) (by norm_num [frame27_3]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem prepared27 : Prepared 11 bounds27 models27 := by
  refine ⟨holds27,?_⟩
  intro j
  fin_cases j
  · exact ready27_0
  · exact ready27_1
  · exact ready27_2
  · exact ready27_3

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.prepared27
