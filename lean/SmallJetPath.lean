import SmallJetRay

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Current (Four)

open Arc SmallSign

namespace Jet

open First (constFn arg)

theorem First.congr {f g : ℝ → ℝ} (hf : First f) (e : ∀r∈unit, f r=g r) : First g := by
  obtain ⟨p,hp,ep⟩ := hf.slope
  let v := fun r=>if r∈unit then p r else (g r-g 0)/r
  have hv : Cont v := hp.congr (fun r hr=>if_pos hr)
  refine ⟨hf.cont.congr (fun r hr=>(e r hr).symm),v,hv,?_⟩
  intro r
  by_cases hr : r∈unit
  · rw [show v r=p r from if_pos hr,←e 0 at_zero,←e r hr,ep]
  · have hn : r≠0 := by rintro rfl; exact hr at_zero
    rw [show v r=(g r-g 0)/r from if_neg hr,mul_div_cancel₀ _ hn]
    ring

def SmoothVec (f : ℝ → Vec) :=
  First (fun r=>(f r).1) ∧ First (fun r=>(f r).2)

theorem vec_const (v : Vec) : SmoothVec (fun _=>v) :=
  ⟨constFn _,constFn _⟩

theorem SmoothVec.dot {f g : ℝ → Vec} (t : Trial) (hf : SmoothVec f) (hg : SmoothVec g) :
    First (fun r=>t.dot (f r) (g r)) :=
  (((constFn t.wx).mul hf.1).mul hg.1).add (((constFn t.wy).mul hf.2).mul hg.2)

structure Path (a : Model) (i : Tag) (x : ℝ) : Prop where
  factor : First (zFac i x)
  U : First (fun r=>(ray a i x r).U)
  iu3 : First (fun r=>(ray a i x r).iu3)
  p : First (fun r=>(ray a i x r).p)
  Q : First (fun r=>(ray a i x r).Q)
  I : First (fun r=>(ray a i x r).I)
  T : SmoothVec (fun r=>(ray a i x r).T a.trial)

theorem path (a : Model) (i : Tag) {x : ℝ} (hx : x∈unit) : Path a i x := by
  have h0 (r : ℝ) (hr : r∈unit) := (ray_mem hx hr).1
  have h1 (r : ℝ) (hr : r∈unit) := (ray_mem hx hr).2
  exact ⟨zFac_first i hx,(poly_first (UP i) hx).congr (fun r _=>UP_eval i (r*x)),
    (poly_first iu3P hx).congr (fun r _=>iu3P_eval (r*x)),
    (poly_first (a.pP i) hx).congr (fun r hr=>a.pP_eval i (h0 r hr) (h1 r hr)),
    (poly_first (a.QP i) hx).congr (fun r hr=>a.QP_eval i (h0 r hr) (h1 r hr)),
    (poly_first (a.IP i) hx).congr (fun r hr=>a.IP_eval i (h0 r hr) (h1 r hr)),
    (poly_first (a.TXP i) hx).congr (fun r _=>a.TXP_eval i (r*x)),
    (poly_first (a.TYP i) hx).congr (fun r _=>a.TYP_eval i (r*x))⟩

end Jet

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.Jet.First.congr
#print axioms KuramotoCore.Round12.SmallArc.Jet.SmoothVec.dot
#print axioms KuramotoCore.Round12.SmallArc.Jet.path
