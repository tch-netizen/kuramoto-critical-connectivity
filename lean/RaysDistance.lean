import RaysValues

noncomputable section
namespace KuramotoCore.Round12.Rays
open SectorTrial hiding E
open Current Hull Arc.Digits

theorem flip_dot {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : A.IsHermitian) (v w : Fin n → ℝ) :
    dotProduct v (A.mulVec w)=dotProduct w (A.mulVec v) := by
  rw [Matrix.dotProduct_mulVec,dotProduct_comm]
  have he : Matrix.vecMul v A=A.mulVec v := by
    calc
      _ = Matrix.vecMul v A.conjTranspose := by rw [show A.conjTranspose=A from h]
      _ = _ := by simp only [Matrix.vecMul_conjTranspose,star_trivial]
  rw [he]

theorem expand_square {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : A.IsHermitian) (v w : Fin n → ℝ) :
    dotProduct (v-w) (A.mulVec (v-w))=
      dotProduct v (A.mulVec v)+dotProduct w (A.mulVec w)-2*dotProduct v (A.mulVec w) := by
  rw [Matrix.mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,flip_dot h w v]
  ring

variable {X Y x y : ℝ} {u v : E} (p : Raw) (i j : Side)

theorem ev_dist (hg : p.sheet.G.IsHermitian) (hu : E.val X Y u=x) (hv : E.val X Y v=y) :
    E.val X Y (dist p i j u v)=mid x*mid y*
      dotProduct ((atR i x).energy-(atR j y).energy)
        (p.sheet.G.mulVec ((atR i x).energy-(atR j y).energy)) := by
  rw [expand_square hg]
  simp only [dist,E.val_sub,E.val_add,E.val_mul,E.val_pow,E.val_num,ev_b hu,ev_b hv,ev_den hu,
    ev_den hv,ev_t hu,ev_t hv,ev_gg p i i hu hu,ev_gg p j j hv hv,ev_gg p i j hu hv,mid]
  norm_num
  ring

theorem ev_cost (hg : p.sheet.G.IsHermitian) (hu : E.val X Y u=x) (hv : E.val X Y v=y)
    (hr : 0<rho x) (hs : 0<rho y) :
    E.val X Y (cost p i j u v)=800000000*fullB x*fullB y*p.sheet.cost (atR i x) (atR j y) := by
  simp only [cost,E.val_add,E.val_sub,E.val_mul,E.val_num,ev_wc p i hu hr,ev_wc p j hv hs,
    ev_tc p i hu hr,ev_tc p j hv hs,ev_b hu,ev_b hv,ev_big hu,ev_big hv,ev_cs i hu,ev_cs j hv,
    ev_sine i hu,ev_sine j hv,ev_dist p i j hg hu hv,Sheet.cost,fullB]
  norm_num
  ring

end KuramotoCore.Round12.Rays
end

#print axioms KuramotoCore.Round12.Rays.ev_cost
