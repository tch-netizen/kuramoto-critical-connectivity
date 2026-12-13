import SmallModelReady
import SmallModel11

noncomputable section
namespace KuramotoCore.Round12.SmallArc
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem holds11 : ∀j,bounds11.Holds (corners 3 j) :=
  Bounds.on_corners (by decide +kernel)

theorem ready11_0 : model11_0.Ready bounds11 := by
  refine pack_ready squares11_0 (by decide +kernel) (by decide +kernel) (by norm_num [frame11_0]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem ready11_1 : model11_1.Ready bounds11 := by
  refine pack_ready squares11_1 (by decide +kernel) (by decide +kernel) (by norm_num [frame11_1]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem ready11_2 : model11_2.Ready bounds11 := by
  refine pack_ready squares11_2 (by decide +kernel) (by decide +kernel) (by norm_num [frame11_2]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem ready11_3 : model11_3.Ready bounds11 := by
  refine pack_ready squares11_3 (by decide +kernel) (by decide +kernel) (by norm_num [frame11_3]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem prepared11 : Prepared 3 bounds11 models11 := by
  refine ⟨holds11,?_⟩
  intro j
  fin_cases j
  · exact ready11_0
  · exact ready11_1
  · exact ready11_2
  · exact ready11_3

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.prepared11
