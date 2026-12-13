import SmallJetRay

noncomputable section
namespace KuramotoCore.Round12.SmallArc.Jet
open Arc SmallSign
open QuarterKernel.WeakTangent (w w_box)

def starLead (a : Model) (i j : Tag) (s : ℝ) :=
  let P := ray a i 1 0
  let Q := ray a j s 0
  let u := zFac i 1 0
  let v := zFac j s 0
  let d := basis i.1-basis j.1
  u^2*P.p+v^2*Q.p+S (j.1-i.1)*(u^2*P.I-v^2*Q.I+
    (u-v)*(2*u*a.trial.dot d (a.trial.k i.1)-2*v*a.trial.dot d (a.trial.k j.1)))

theorem ray_price (a : Model) (i : Tag) (x : ℝ) :
    (ray a i x 0).p+(ray a i x 0).I-2*a.trial.gR i.1=(a.right i.1 i.2 0).val ∧
    (ray a i x 0).p-(ray a i x 0).I-2*a.trial.gL i.1=(a.left i.1 i.2 0).val := by
  have hu : chartH (0*x)=0 := by norm_num [chartH,denP]
  have hz : chartZ i.2 (0*x)=0 := by simp only [chartZ,hu,neg_zero,ite_self]
  have he (v : Fin 5 → Coeff) : Model.b4 v (Model.tau 0)=(v 0).val := by
    norm_num [Model.b4,Model.tau]
  simp only [ray,Model.spot,Model.node,hu,hz,he]
  constructor <;> linarith only [a.trial.g_diff i.1]

theorem front_dot (t : Trial) :
    t.dot (basis 0-basis 1) (t.k 0)= -t.gR 0 ∧
    t.dot (basis 0-basis 1) (t.k 1)= -t.gL 1 := by
  have he (k : Fin 4) :
      t.dot (basis 0-basis 1) (t.k k)= -t.dot (basis 1-basis 0) (t.k k) := by
    rw [t.dot_sub,t.dot_sub]
    ring
  exact ⟨he 0,he 1⟩

theorem starLead_right {a : Model} {i j : Tag} (h : a.Tangent) (ht : a.taper 0=true)
    (hi : i.1=0) (hj : j.1=1) (s : ℝ) :
    starLead a i j s=(zFac i 1 0)^2*starFlat.val+(zFac j s 0)^2*starSteep.val+
      2*zFac i 1 0*zFac j s 0*starG.val := by
  have hp := (ray_price a i 1).1
  have hq := (ray_price a j s).2
  obtain ⟨hg,_,hm⟩ := h ht
  change a.trial.gR 0+a.trial.gL 1=starG.val at hg
  rw [hi,(hm i.2).1] at hp
  rw [hj,(hm j.2).2.2.1] at hq
  simp only [starLead,hi,hj,show S (1-0)=1 by rfl,
    (front_dot a.trial).1,(front_dot a.trial).2]
  linear_combination (zFac i 1 0)^2*hp+(zFac j s 0)^2*hq+
    (2*zFac i 1 0*zFac j s 0)*hg

theorem starLead_left {a : Model} {i j : Tag} (h : a.Tangent) (ht : a.taper 0=true)
    (hi : i.1=0) (hj : j.1=3) (s : ℝ) :
    starLead a i j s=(zFac i 1 0)^2*starFlat.val+(zFac j s 0)^2*starSteep.val+
      2*zFac i 1 0*zFac j s 0*starG.val := by
  have hp := (ray_price a i 1).2
  have hq := (ray_price a j s).1
  obtain ⟨_,hg,hm⟩ := h ht
  change a.trial.gR 3+a.trial.gL 0=starG.val at hg
  rw [hi,(hm i.2).2.1] at hp
  rw [hj,(hm j.2).2.2.2] at hq
  have hd : a.trial.dot (basis 0-basis 3) (a.trial.k 0)=a.trial.gL 0 := rfl
  have he : a.trial.dot (basis 0-basis 3) (a.trial.k 3)=a.trial.gR 3 := rfl
  simp only [starLead,hi,hj,show S (3-0)= -1 by rfl,hd,he]
  linear_combination (zFac i 1 0)^2*hp+(zFac j s 0)^2*hq+
    (2*zFac i 1 0*zFac j s 0)*hg

theorem starLead_eq {a : Model} {i j : Tag} (h : a.Tangent) (ht : a.taper 0=true)
    (hi : i.1=0) (hj : j.1=1 ∨ j.1=3) (hn : i.2≠j.2) (s : ℝ) :
    starLead a i j s=((2*width)^2*starSteep).val*(s-iwCoeff.val)^2 := by
  have hu := hj.elim (fun he=>starLead_right h ht hi he s) (fun he=>starLead_left h ht hi he s)
  have hv : 0<w := by linarith only [w_box.1]
  rw [hu,zFac_zero,zFac_zero]
  norm_num only [starFlat,starSteep,width,Coeff.val_mul,Coeff.val_pow,
    Coeff.val_num,Coeff.val_rat,Nat.cast_ofNat,Int.cast_ofNat,iwCoeff_val,wCoeff_val]
  field_simp
  generalize i.2=x at hn ⊢
  generalize j.2=y at hn ⊢
  cases x <;> cases y <;> first | contradiction | simp only [eps,Bool.false_eq_true,if_true,if_false]; ring

end KuramotoCore.Round12.SmallArc.Jet
end

#print axioms KuramotoCore.Round12.SmallArc.Jet.starLead_eq
