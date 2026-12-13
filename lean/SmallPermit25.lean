import SmallModelReady
import SmallModel25

noncomputable section
namespace KuramotoCore.Round12.SmallArc
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem holds25 : ∀j,bounds25.Holds (corners 9 j) :=
  Bounds.on_corners (by decide +kernel)

theorem ready25_0 : model25_0.Ready bounds25 := by
  refine pack_ready squares25_0 (by decide +kernel) (by decide +kernel) (by norm_num [frame25_0]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem ready25_1 : model25_1.Ready bounds25 := by
  refine pack_ready squares25_1 (by decide +kernel) (by decide +kernel) (by norm_num [frame25_1]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem ready25_2 : model25_2.Ready bounds25 := by
  refine pack_ready squares25_2 (by decide +kernel) (by decide +kernel) starFrame_sum ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · apply pack_star; intro s; cases s <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem ready25_3 : model25_3.Ready bounds25 := by
  refine pack_ready squares25_3 (by decide +kernel) (by decide +kernel) (by norm_num [frame25_3]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem prepared25 : Prepared 9 bounds25 models25 := by
  refine ⟨holds25,?_⟩
  intro j
  fin_cases j
  · exact ready25_0
  · exact ready25_1
  · exact ready25_2
  · exact ready25_3

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.prepared25
