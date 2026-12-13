import SmallModelReady
import SmallModel12

noncomputable section
namespace KuramotoCore.Round12.SmallArc
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem holds12 : ∀j,bounds12.Holds (corners 4 j) :=
  Bounds.on_corners (by decide +kernel)

theorem ready12_0 : model12_0.Ready bounds12 := by
  refine pack_ready squares12_0 (by decide +kernel) (by decide +kernel) (by norm_num [frame12_0]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem ready12_1 : model12_1.Ready bounds12 := by
  refine pack_ready squares12_1 (by decide +kernel) (by decide +kernel) (by norm_num [frame12_1]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem ready12_2 : model12_2.Ready bounds12 := by
  refine pack_ready squares12_2 (by decide +kernel) (by decide +kernel) starFrame_sum ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · apply pack_star; intro s; cases s <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem ready12_3 : model12_3.Ready bounds12 := by
  refine pack_ready squares12_3 (by decide +kernel) (by decide +kernel) (by norm_num [frame12_3]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem prepared12 : Prepared 4 bounds12 models12 := by
  refine ⟨holds12,?_⟩
  intro j
  fin_cases j
  · exact ready12_0
  · exact ready12_1
  · exact ready12_2
  · exact ready12_3

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.prepared12
