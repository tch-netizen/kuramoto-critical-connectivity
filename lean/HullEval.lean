import HullForms

noncomputable section
namespace KuramotoCore.Round12.Hull
open Real Arc.Digits

theorem edot_scaled {n : ℕ} {X Y a b : ℝ} {v w : Fin n → E} {r s : Fin n → ℝ}
    (hv : ∀i,E.val X Y (v i)=a*r i) (hw : ∀i,E.val X Y (w i)=b*s i) :
    E.val X Y (edot v w)=a*b*dotProduct r s := by
  rw [val_edot]
  simp only [dotProduct,hv,hw,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem bil_scaled {n : ℕ} (A : Fin n → Fin n → ℤ)
    {X Y a b : ℝ} {v w : Fin n → E} {r s : Fin n → ℝ}
    (hv : ∀i,E.val X Y (v i)=a*r i) (hw : ∀i,E.val X Y (w i)=b*s i) :
    E.val X Y (bil A v w)=a*b*dotProduct r ((castEntries A).mulVec s) := by
  unfold bil
  refine edot_scaled hv ?_
  intro i
  rw [val_edot]
  simp only [Matrix.mulVec,dotProduct,val_zi,hw,castEntries,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

variable {t q : Point} {X Y x y L N : ℝ}

theorem rep_small (h : Rep t X Y x L) : ∀i,E.val X Y (t.small i)=L^5*c5 x i := by
  have hc := fun n => (rep_harm h n).1
  have hs := fun n => (rep_harm h n).2
  intro i
  fin_cases i <;> norm_num [Point.small,c5,h.1,hc,hs] <;> ring

theorem rep_full (h : Rep t X Y x L) : ∀i,E.val X Y (t.full i)=L^5*b5 x i := by
  have hc := fun n => (rep_harm h n).1
  have hs := fun n => (rep_harm h n).2
  intro i
  fin_cases i <;> norm_num [Point.full,b5,h.1,hc,hs] <;> ring

theorem rep_pick (h : Rep t X Y x L) : ∀i,E.val X Y (t.pick i)=L^4*e x i := by
  have hc := fun n => (rep_harm h n).1
  have hs := fun n => (rep_harm h n).2
  intro i
  fin_cases i <;> norm_num [Point.pick,e,h.1,h.2.1,h.2.2,hc,hs] <;> ring

theorem rep_dev (ht : Rep t X Y x L) (hq : Rep q X Y y N) :
    ∀i,E.val X Y (dev t q i)=(L^5*N^5)*(c5 x-c5 y) i := by
  intro i
  simp only [dev,E.val_sub,E.val_mul,rep_small ht,rep_small hq,E.val_pow,ht.1,hq.1,Pi.sub_apply]
  ring

theorem rep_c2 (ht : Rep t X Y x L) :
    E.val X Y (t.harm 2).1=L^2*cos (2*x) := by simpa using (rep_harm ht 2).1
theorem rep_s2 (ht : Rep t X Y x L) :
    E.val X Y (t.harm 2).2=L^2*sin (2*x) := by simpa using (rep_harm ht 2).2
theorem rep_s4 (ht : Rep t X Y x L) :
    E.val X Y (t.harm 4).2=L^4*sin (4*x) := by simpa using (rep_harm ht 4).2

theorem rep_cross (ht : Rep t X Y x L) (hq : Rep q X Y y N) :
    E.val X Y (cross t q)=L^2*N^2*cos (2*(x-y)) := by
  rw [cross,E.val_add,E.val_mul,E.val_mul,rep_c2 ht,rep_s2 ht,rep_c2 hq,rep_s2 hq,mul_sub,cos_sub]
  ring

theorem rep_dot (z : Fin 15 → ℤ) (ht : Rep t X Y x L) :
    E.val X Y (edot t.vec (fun i=>zi (z i)))=L^7*dotProduct (b7 x) (fun i=>(z i:ℝ)) := by
  rw [val_edot]
  simp only [val_zi,dotProduct,rep_vec ht,Finset.mul_sum,mul_assoc]

theorem rep_ej (p : Price) (ht : Rep t X Y x L) :
    ∀j,E.val X Y (ej p t j)=L^7*p.data.J x j :=
  fun j=>rep_dot (fun i=>p.F i j) ht

theorem rep_ea (p : Price) (ht : Rep t X Y x L) :
    E.val X Y (ea p t)=L^7*p.data.A x := rep_dot p.a ht

theorem rep_eb (p : Price) (ht : Rep t X Y x L) :
    E.val X Y (eb p t)=4*L^11*p.data.B x := by
  simp only [eb,E.val_add,E.val_mul,E.val_pow,rep_dot p.H ht,rep_s2 ht,rep_s4 ht,ht.1,val_zi,
    E.val_num,Price.data]
  norm_num
  ring

theorem rep_ep (p : Price) (ht : Rep t X Y x L) (hq : Rep q X Y y N) :
    E.val X Y (ep p t q)=L^12*N^12*p.data.P x y := by
  have hs : E.val X Y (zi p.s)=p.data.s := val_zi _ _ _
  have hM : castEntries p.M=p.data.M := rfl
  simp only [ep,E.val_add,E.val_sub,E.val_mul,E.val_pow,E.val_num,ht.1,hq.1,hs,hM,
    edot_scaled (rep_ej p ht) (rep_pick hq),edot_scaled (rep_ej p hq) (rep_pick ht),
    bil_scaled p.M (rep_full ht) (rep_full hq),rep_s2 ht,rep_s2 hq,rep_cross ht hq,Data.P]
  norm_num
  ring

theorem rep_ek (p : Price) (ht : Rep t X Y x L) (hq : Rep q X Y y N) :
    E.val X Y (ek p t q)=4*L^12*N^12*p.data.K x y := by
  have hf : castEntries p.f=p.data.f := rfl
  simp only [ek,E.val_add,E.val_sub,E.val_mul,E.val_pow,E.val_num,ht.1,hq.1,hf,ht.2.1,ht.2.2,
    hq.2.1,hq.2.2,rep_ea p ht,rep_ea p hq,rep_eb p ht,rep_eb p hq,
    bil_scaled p.f (rep_dev ht hq) (rep_dev ht hq),rep_s2 ht,rep_s2 hq,Data.K,cos_sub,sin_sub]
  norm_num
  ring

end KuramotoCore.Round12.Hull
end

#print axioms KuramotoCore.Round12.Hull.rep_ek
#print axioms KuramotoCore.Round12.Hull.rep_ep
