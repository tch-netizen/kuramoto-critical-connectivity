import SmallModelReady
import SmallModel00

noncomputable section
namespace KuramotoCore.Round12.SmallArc
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem holds00 : ∀j,bounds00.Holds (corners 0 j) :=
  Bounds.on_corners (by decide +kernel)

theorem ready00_0 : model00_0.Ready bounds00 := by
  refine pack_ready squares00_0 (by decide +kernel) (by decide +kernel) (by norm_num [frame00_0]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem ready00_1 : model00_1.Ready bounds00 := by
  refine pack_ready squares00_1 (by decide +kernel) (by decide +kernel) (by norm_num [frame00_1]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem ready00_2 : model00_2.Ready bounds00 := by
  refine pack_ready squares00_2 (by decide +kernel) (by decide +kernel) starFrame_sum ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · apply pack_star; intro s; cases s <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem ready00_3 : model00_3.Ready bounds00 := by
  refine pack_ready squares00_3 (by decide +kernel) (by decide +kernel) (by norm_num [frame00_3]) ?_ ?_
  · intro i s
    fin_cases i <;> cases s <;> rfl
  · intro h; contradiction

theorem prepared00 : Prepared 0 bounds00 models00 := by
  refine ⟨holds00,?_⟩
  intro j
  fin_cases j
  · exact ready00_0
  · exact ready00_1
  · exact ready00_2
  · exact ready00_3

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.prepared00
