import SmallModelReady
import SmallArcNode
import SmallSignAtlas

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Current (Four)

open Arc SmallSign

namespace Jet

abbrev unit := Set.Icc (0:ℝ) 1
abbrev Cont (f : ℝ → ℝ) := ContinuousOn f unit

theorem at_zero : (0:ℝ)∈unit := ⟨le_rfl,zero_le_one⟩

structure First (f : ℝ → ℝ) : Prop where
  cont : Cont f
  slope : ∃g : ℝ → ℝ,Cont g ∧ ∀r,f r=f 0+r*g r

namespace First

variable {f g : ℝ → ℝ}

theorem constFn (a : ℝ) : First (fun _=>a) :=
  ⟨continuousOn_const,fun _=>0,continuousOn_const,by simp⟩

theorem arg : First (fun r=>r) := ⟨continuousOn_id,fun _=>1,continuousOn_const,by simp⟩

theorem add (hf : First f) (hg : First g) : First (fun r=>f r+g r) := by
  obtain ⟨u,hu,eu⟩ := hf.slope
  obtain ⟨v,hv,ev⟩ := hg.slope
  refine ⟨hf.cont.add hg.cont,fun r=>u r+v r,hu.add hv,?_⟩
  intro r
  rw [eu r,ev r]
  ring

theorem neg (hf : First f) : First (fun r=> -f r) := by
  obtain ⟨u,hu,eu⟩ := hf.slope
  refine ⟨hf.cont.neg,fun r=> -u r,hu.neg,?_⟩
  intro r
  rw [eu r]
  ring

theorem sub (hf : First f) (hg : First g) : First (fun r=>f r-g r) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem mul (hf : First f) (hg : First g) : First (fun r=>f r*g r) := by
  obtain ⟨u,hu,eu⟩ := hf.slope
  obtain ⟨v,hv,ev⟩ := hg.slope
  refine ⟨hf.cont.mul hg.cont,fun r=>u r*g r+f 0*v r,
    (hu.mul hg.cont).add (continuousOn_const.mul hv),?_⟩
  intro r
  change f r*g r=f 0*g 0+r*(u r*g r+f 0*v r)
  rw [eu r,ev r]
  ring

theorem pow (hf : First f) (n : ℕ) : First (fun r=>f r^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact constFn _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem div (hf : First f) (hg : First g) (h : ∀r∈unit,g r≠0) :
    First (fun r=>f r/g r) := by
  obtain ⟨u,hu,eu⟩ := hf.slope
  obtain ⟨v,hv,ev⟩ := hg.slope
  have h0 := h 0 at_zero
  let p := fun r=>(u r*g 0-f 0*v r)/(g r*g 0)
  have hp : Cont p :=
    ((hu.mul continuousOn_const).sub (continuousOn_const.mul hv)).div
      (hg.cont.mul continuousOn_const) (fun r hr=>mul_ne_zero (h r hr) h0)
  let q := fun r=>if g r=0 then (f r/g r-f 0/g 0)/r else p r
  have hq : Cont q := hp.congr (fun r hr=>if_neg (h r hr))
  refine ⟨hf.cont.div hg.cont h,q,hq,?_⟩
  intro r
  dsimp [q,p]
  split
  · by_cases hr : r=0
    · simp [hr]
    rw [mul_div_cancel₀ _ hr]
    ring
  · rename_i hr
    field_simp
    rw [eu r,ev r]
    ring

end First

end Jet

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.Jet.First.mul
#print axioms KuramotoCore.Round12.SmallArc.Jet.First.div
