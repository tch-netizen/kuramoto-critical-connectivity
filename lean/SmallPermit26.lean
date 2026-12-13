import SmallModelReady
import SmallModel26

noncomputable section
namespace KuramotoCore.Round12.SmallArc
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem holds26 : ∀j,bounds26.Holds (corners 10 j) :=
  Bounds.on_corners (by decide +kernel)

theorem ready26_0 : model26_0.Ready bounds26 := by
  refine pack_ready squares26_0 (by decide +kernel) (by decide +kernel) (by norm_num [frame26_0]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem ready26_1 : model26_1.Ready bounds26 := by
  refine pack_ready squares26_1 (by decide +kernel) (by decide +kernel) (by norm_num [frame26_1]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem ready26_2 : model26_2.Ready bounds26 := by
  refine pack_ready squares26_2 (by decide +kernel) (by decide +kernel) (by norm_num [frame26_2]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem ready26_3 : model26_3.Ready bounds26 := by
  refine pack_ready squares26_3 (by decide +kernel) (by decide +kernel) (by norm_num [frame26_3]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem prepared26 : Prepared 10 bounds26 models26 := by
  refine ⟨holds26,?_⟩
  intro j
  fin_cases j
  · exact ready26_0
  · exact ready26_1
  · exact ready26_2
  · exact ready26_3

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.prepared26
