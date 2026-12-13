import SmallJetRay

noncomputable section
namespace KuramotoCore.Round12.SmallArc.Jet
open SmallSign
open First (constFn)

theorem terms_first (l : Terms Coeff) {x y : ℝ} (hx : x∈unit) (hy : y∈unit) :
    First (fun r=>evalTerms Coeff.val (r*x) (r*y) l) := by
  induction l with
  | nil => exact constFn 0
  | cons t l ih =>
    obtain ⟨w,p,q⟩ := t
    simp only [evalTerms_cons]
    exact (((constFn w.val).mul (poly_first p hx)).mul (poly_first q hy)).add ih

theorem ray_budget {a : Model} (hb : a.Roots) (i : Tag) {x : ℝ} (hx : x∈unit) :
    ∃g : ℝ → ℝ,Cont g ∧ ∀r∈unit,(ray a i x r).B=r^2*g r := by
  let q := fourP (a.B i.1 i.2)
  obtain ⟨v,hv,hq⟩ := (poly_first q hx).slope
  have h0 : q.eval Coeff.val (0*x)=0 := by
    rw [zero_mul,fourP_eval _ le_rfl zero_le_one]
    norm_num [Model.b4,Model.tau,chartH,hb i.1 i.2]
  refine ⟨fun r=>zFac (i.1,false) x r*v r,(zFac_first _ hx).cont.mul hv,?_⟩
  intro r hr
  have hm := ray_mem hx hr
  have hz : chartH (r*x)=r*zFac (i.1,false) x r := ray_z a (i.1,false) x r
  change (a.spot i (r*x)).B=_
  rw [←a.BP_eval i hm.1 hm.2,Model.BP,SmallSign.Poly.eval_mul,hP_eval,hz]
  change r*zFac (i.1,false) x r*q.eval Coeff.val (r*x)=_
  rw [hq r,h0]
  ring

theorem eq_four {a : Model} (hb : a.Roots) (i j : Tag) {x y : ℝ}
    (hx : x∈unit) (hy : y∈unit) :
    ∃g : ℝ → ℝ,Cont g ∧ ∀r∈unit,a.trial.eqN (a.spot i (r*x)) (a.spot j (r*y))=r^4*g r := by
  obtain ⟨u,hu,eu⟩ := ray_budget hb i hx
  obtain ⟨v,hv,ev⟩ := ray_budget hb j hy
  let k := fun r=>evalTerms Coeff.val (r*x) (r*y) (a.kernelTerms i j)
  let w := fun (z r : ℝ)=>iu3P.eval Coeff.val (r*z)
  have hk : Cont k := (terms_first _ hx hy).cont
  have hw : Cont (w x) := (poly_first _ hx).cont
  have ht : Cont (w y) := (poly_first _ hy).cont
  have h1 : Cont (fun r=>zFac i x r^2) := (zFac_first i hx).cont.pow 2
  have h2 : Cont (fun r=>zFac j y r^2) := (zFac_first j hy).cont.pow 2
  refine ⟨fun r=> -(zFac i x r^2*zFac j y r^2*k r)+
    (zFac i x r^2*u r*w y r+w x r*(zFac j y r^2*v r))/totalCap,
    ((h1.mul h2).mul hk).neg.add
      ((((h1.mul hu).mul ht).add (hw.mul (h2.mul hv))).div_const _),?_⟩
  intro r hr
  have mx := ray_mem hx hr
  have my := ray_mem hy hr
  have ek : k r=a.trial.kernelN (ray a i x r) (ray a j y r)+35/1000 :=
    a.kernel_eval i j mx.1 mx.2 my.1 my.2
  have ew (t : Tag) (z : ℝ) : w z r=(ray a t z r).iu3 := iu3P_eval _
  change a.trial.eqN (ray a i x r) (ray a j y r)=_
  rw [Trial.eqN,ray_z,ray_z,eu r hr,ev r hr,←ew i x,←ew j y,←ek]
  ring

end KuramotoCore.Round12.SmallArc.Jet
end

#print axioms KuramotoCore.Round12.SmallArc.Jet.eq_four
