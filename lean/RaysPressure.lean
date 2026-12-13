import RaysDistance

noncomputable section
namespace KuramotoCore.Round12.Rays
open SectorTrial hiding E
open Current Hull Arc.Digits

theorem label_pair (P : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    dotProduct (label i) (P.mulVec (label j))=P i j := by
  rw [dotProduct_comm,dot_label]
  exact dot_label _ _

variable {X Y x y : ℝ} {u v : E} (p : Raw) (i j : Side)

theorem pair_eq (a d : Ray) :
    p.sheet.pair a d=a.D*average p a (idx d.k)+d.D*average p d (idx a.k)-
      2*dotProduct a.correction (p.sheet.Q.mulVec d.correction)+
      a.D*average p a 6*d.D+d.D*average p d 6*a.D+
      (p.c:ℝ)/100000000/8*(p.P a.k d.k:ℝ) := by
  rw [Sheet.pair,dot_label,dot_label,label_pair]
  rfl

theorem ev_pressure (hu : E.val X Y u=x) (hv : E.val X Y v=y)
    (hr : 0<rho x) (hs : 0<rho y) :
    E.val X Y (pressure p i j u v)=800000000*fullB x*fullB y*p.sheet.pair (atR i x) (atR j y) := by
  simp only [pressure,E.val_add,E.val_sub,E.val_mul,E.val_num,E.val_lit,val_zi,ev_big hu,ev_big hv,
    ev_dyn p i hu hr,ev_dyn p j hv hs,ev_db i hu,ev_db j hv,ev_qq p i j hu hv hr hs,pair_eq]
  norm_num [atR]
  ring

def target (p : Raw) (g : Bool) (a d : Ray) :=
  if g then p.sheet.pair a d-p.sheet.cost a d else p.sheet.pair a d

theorem ev_form (hg : p.sheet.G.IsHermitian) (g : Bool) (hr : 0<rho x) (hs : 0<rho y) :
    E.val x y (form p g i j)=800000000*fullB x*fullB y*target p g (atR i x) (atR j y) := by
  have h₁ := ev_pressure p i j (E.val_x x y) (E.val_y x y) hr hs
  have h₂ := ev_cost p i j hg (E.val_x x y) (E.val_y x y) hr hs
  cases g
  · exact h₁
  · simp only [form,if_true,E.val_sub,h₁,h₂,target,mul_sub]

theorem target_symm (hq : p.sheet.Q.IsHermitian) (hp : p.sheet.P.IsHermitian)
    (g : Bool) (a d : Ray) : target p g a d=target p g d a := by
  have he : p.sheet.pair a d=p.sheet.pair d a := by
    unfold Sheet.pair
    rw [flip_dot hq a.correction d.correction,flip_dot hp (label a.k) (label d.k)]
    ring
  have hc : p.sheet.cost a d=p.sheet.cost d a := by
    unfold Sheet.cost
    rw [← neg_sub a.energy d.energy,Matrix.mulVec_neg,neg_dotProduct,dotProduct_neg]
    ring
  rw [target,target,he,hc]

end KuramotoCore.Round12.Rays
end

#print axioms KuramotoCore.Round12.Rays.ev_form
#print axioms KuramotoCore.Round12.Rays.target_symm
