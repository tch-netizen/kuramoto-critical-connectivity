import SmallModelReady
import SmallModel01

noncomputable section
namespace KuramotoCore.Round12.SmallArc
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem holds01 : ∀j,bounds01.Holds (corners 1 j) :=
  Bounds.on_corners (by decide +kernel)

theorem ready01_0 : model01_0.Ready bounds01 := by
  refine pack_ready squares01_0 (by decide +kernel) (by decide +kernel) (by norm_num [frame01_0]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem ready01_1 : model01_1.Ready bounds01 := by
  refine pack_ready squares01_1 (by decide +kernel) (by decide +kernel) (by norm_num [frame01_1]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem ready01_2 : model01_2.Ready bounds01 := by
  refine pack_ready squares01_2 (by decide +kernel) (by decide +kernel) starFrame_sum ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · apply pack_star; intro s; cases s <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem ready01_3 : model01_3.Ready bounds01 := by
  refine pack_ready squares01_3 (by decide +kernel) (by decide +kernel) (by norm_num [frame01_3]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem prepared01 : Prepared 1 bounds01 models01 := by
  refine ⟨holds01,?_⟩
  intro j
  fin_cases j
  · exact ready01_0
  · exact ready01_1
  · exact ready01_2
  · exact ready01_3

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.prepared01
