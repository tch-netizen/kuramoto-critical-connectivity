import SmallModelReady
import SmallModel24

noncomputable section
namespace KuramotoCore.Round12.SmallArc
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem holds24 : ∀j,bounds24.Holds (corners 8 j) :=
  Bounds.on_corners (by decide +kernel)

theorem ready24_0 : model24_0.Ready bounds24 := by
  refine pack_ready squares24_0 (by decide +kernel) (by decide +kernel) (by norm_num [frame24_0]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem ready24_1 : model24_1.Ready bounds24 := by
  refine pack_ready squares24_1 (by decide +kernel) (by decide +kernel) (by norm_num [frame24_1]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem ready24_2 : model24_2.Ready bounds24 := by
  refine pack_ready squares24_2 (by decide +kernel) (by decide +kernel) starFrame_sum ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · apply pack_star; intro s; cases s <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem ready24_3 : model24_3.Ready bounds24 := by
  refine pack_ready squares24_3 (by decide +kernel) (by decide +kernel) (by norm_num [frame24_3]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem prepared24 : Prepared 8 bounds24 models24 := by
  refine ⟨holds24,?_⟩
  intro j
  fin_cases j
  · exact ready24_0
  · exact ready24_1
  · exact ready24_2
  · exact ready24_3

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.prepared24
