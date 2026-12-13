import HullEval
import S7Phases

noncomputable section
namespace KuramotoCore.Round12.Hull
open Real Arc.Digits

def spin (i : Fin 4) (r : ℝ) :=
  ![0,π/2,π,-(π/2)] i + 2*arctan r

theorem ray_rep (i : Fin 4) (u v : E) (X Y r : ℝ)
    (hu : E.val X Y u=r*E.val X Y v) :
    Rep (ray i u v) X Y (spin i r) ((E.val X Y v)^2*(1+r^2)) := by
  have hr : 0<1+r^2 := by positivity
  fin_cases i <;>
    norm_num [Rep,ray,spin,hu,cos_add,sin_add,S7Physical.cos_double_arctan,
      S7Physical.sin_double_arctan,S7Physical.stereoCos,S7Physical.stereoSin] <;>
    repeat' first | constructor | (field_simp; ring) | ring

def charge (p : Price) (gap : Bool) (x y : ℝ) : ℝ :=
  if gap then 4*(p.data.P x y-p.data.K x y) else p.data.P x y

theorem rep_ef (p : Price) (gap : Bool) (i j : Fin 4) (u v w z : E)
    (X Y x y L N : ℝ)
    (ht : Rep (ray i u v) X Y x L) (hq : Rep (ray j w z) X Y y N) :
    E.val X Y (ef p gap i j u v w z)=L^12*N^12*charge p gap x y := by
  cases gap
  · exact rep_ep p ht hq
  · simp only [ef,if_true,E.val_sub,E.val_mul,E.val_num,rep_ep p ht hq,rep_ek p ht hq,charge]
    norm_num
    ring

def target (p : Price) (gap : Bool) (i j : Fin 4) (x y : ℝ) :=
  E.val x y (ef p gap i j E.x 1 E.y 1)

theorem val_continuous (z : E) : Continuous (fun t : ℝ × ℝ=> E.val t.1 t.2 z) := by
  induction z with
  | x => exact continuous_fst
  | y => exact continuous_snd
  | lit _ => exact continuous_const
  | add _ _ hl hr => exact hl.add hr
  | sub _ _ hl hr => exact hl.sub hr
  | mul _ _ hl hr => exact hl.mul hr

theorem target_continuous (p : Price) (gap : Bool) (i j : Fin 4) :
    Continuous (Function.uncurry (target p gap i j)) :=
  val_continuous _

theorem target_eval (p : Price) (gap : Bool) (i j : Fin 4) (u v w z : E)
    (X Y x y : ℝ)
    (hu : E.val X Y u=x*E.val X Y v) (hw : E.val X Y w=y*E.val X Y z) :
    E.val X Y (ef p gap i j u v w z)=(E.val X Y v)^24*(E.val X Y z)^24*target p gap i j x y := by
  unfold target
  rw [rep_ef _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ray_rep i u v X Y x hu) (ray_rep j w z X Y y hw),
    rep_ef _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ray_rep i E.x 1 x y x (by simp))
      (ray_rep j E.y 1 x y y (by simp))]
  simp only [E.val_num,Nat.cast_one,one_pow,one_mul,mul_pow,← pow_mul]
  ring

end KuramotoCore.Round12.Hull
end

#print axioms KuramotoCore.Round12.Hull.target_eval
