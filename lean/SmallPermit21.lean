import SmallModelReady
import SmallModel21

noncomputable section
namespace KuramotoCore.Round12.SmallArc
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem holds21 : ∀j,bounds21.Holds (corners 6 j) :=
  Bounds.on_corners (by decide +kernel)

theorem ready21_0 : model21_0.Ready bounds21 := by
  refine pack_ready squares21_0 (by decide +kernel) (by decide +kernel) (by norm_num [frame21_0]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem ready21_1 : model21_1.Ready bounds21 := by
  refine pack_ready squares21_1 (by decide +kernel) (by decide +kernel) (by norm_num [frame21_1]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem ready21_2 : model21_2.Ready bounds21 := by
  refine pack_ready squares21_2 (by decide +kernel) (by decide +kernel) (by norm_num [frame21_2]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem ready21_3 : model21_3.Ready bounds21 := by
  refine pack_ready squares21_3 (by decide +kernel) (by decide +kernel) (by norm_num [frame21_3]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem prepared21 : Prepared 6 bounds21 models21 := by
  refine ⟨holds21,?_⟩
  intro j
  fin_cases j
  · exact ready21_0
  · exact ready21_1
  · exact ready21_2
  · exact ready21_3

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.prepared21
