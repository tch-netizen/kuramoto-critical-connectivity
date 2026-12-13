import RaysVectors

noncomputable section
namespace KuramotoCore.Round12.Rays
open SectorTrial hiding E
open Current Hull Arc.Digits

def average (p : Raw) (a : Ray) (k : Fin 7) :=
  ws (bern a.z) (fun j=>(p.W a.half j k:ℝ))

variable {X Y x y : ℝ} {u v : E} (p : Raw) (i j : Side)

theorem ev_col (hu : E.val X Y u=x) (hr : 0<rho x) (k : Fin 7) :
    E.val X Y (col p i u k)=rho x^3*average p (atR i x) k := by
  have hh : ∀j,E.val X Y (zi (p.W (slot8 i) j k))=1*(p.W (slot8 i) j k:ℝ) :=
    fun j=>by simp
  rw [col,edot_scaled (ev_beta i hu hr) hh,mul_one]
  rfl

theorem ev_dyn (hu : E.val X Y u=x) (hr : 0<rho x) (k : Fin 7) :
    E.val X Y (dyn p i u k)=fullB x*(atR i x).D*average p (atR i x) k := by
  simp only [dyn,E.val_mul,E.val_pow,ev_dust i hu,ev_t hu,ev_col p i hu hr,fullB,mid]
  ring

theorem ev_wc (hu : E.val X Y u=x) (hr : 0<rho x) :
    E.val X Y (wc p i u)=800000000*fullB x*p.sheet.weight (atR i x) := by
  simp only [wc,E.val_add,E.val_mul,E.val_lit,E.val_num,ev_dyn p i hu hr,ev_big hu,val_zi,
    Sheet.weight,dot_label]
  change (↑(800000000:ℕ):ℝ)*_+_=800000000*fullB x*
    ((atR i x).D*average p (atR i x) 0+(p.c:ℝ)/100000000/8*(p.a i.1:ℝ))
  norm_num
  ring

theorem ev_tc (hu : E.val X Y u=x) (hr : 0<rho x) :
    E.val X Y (tc p i u)=800000000*mid x*p.sheet.torque (atR i x) := by
  simp only [tc,turn,E.val_add,E.val_mul,E.val_pow,E.val_lit,E.val_num,val_zi,ev_b hu,ev_ucs i hu,
    ev_t hu,ev_den hu,ev_dust i hu,ev_col p i hu hr]
  change _=800000000*mid x*((p.G 0 0:ℝ)*((atR i x).S*(atR i x).C)+
    (atR i x).D*average p (atR i x) 1+(p.c:ℝ)/100000000/8*(p.b i.1:ℝ))
  norm_num [mid]
  ring

theorem ev_gg (hu : E.val X Y u=x) (hv : E.val X Y v=y) :
    E.val X Y (gg p i j u v)=tau x^4*tau y^4*
      dotProduct (atR i x).energy (p.sheet.G.mulVec (atR j y).energy) := by
  rw [gg,bil_scaled _ (ev_fN i hu) (ev_fN j hv),←sparse_bil p.G (reduce_f i x) (reduce_f j y)]
  rfl

theorem ev_qq (hu : E.val X Y u=x) (hv : E.val X Y v=y) (hr : 0<rho x) (hs : 0<rho y) :
    E.val X Y (qq p i j u v)=fullB x*fullB y*
      dotProduct (atR i x).correction (p.sheet.Q.mulVec (atR j y).correction) := by
  rw [qq,bil_scaled _ (ev_vN i hu hr) (ev_vN j hv hs),←sparse_bil p.Q (reduce_v i x) (reduce_v j y)]
  rfl

end KuramotoCore.Round12.Rays
end

#print axioms KuramotoCore.Round12.Rays.ev_dyn
#print axioms KuramotoCore.Round12.Rays.ev_qq
