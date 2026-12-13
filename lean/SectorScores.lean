import SectorProfile

noncomputable section
namespace KuramotoCore.Round12.SectorTrial
open Current

variable {m d b : ℕ}

def ws (w f : Fin m → ℝ) := ∑i,w i*f i

def blend (w : Fin m → ℝ) (M : Fin m → Four) (k : Fin 4) := ws w (fun i=>M i k)

theorem ws_const {w : Fin m → ℝ} (hw : ∑i,w i=1) (a : ℝ) :
    ws w (fun _=>a)=a := by
  unfold ws
  rw [←Finset.sum_mul,hw,one_mul]

theorem ws_mul (w f : Fin m → ℝ) (a : ℝ) :
    ws w (fun i=>a*f i)=a*ws w f := by
  unfold ws
  simp_rw [Finset.mul_sum,mul_left_comm a]

theorem ws_mul' (w f : Fin m → ℝ) (a : ℝ) :
    ws w (fun i=>f i*a)=ws w f*a := by
  unfold ws
  simp_rw [Finset.sum_mul,mul_assoc]

theorem ws_sub (w f g : Fin m → ℝ) :
    ws w (fun i=>f i-g i)=ws w f-ws w g := by
  simp only [ws,mul_sub,Finset.sum_sub_distrib]

theorem ws_add (w f g : Fin m → ℝ) :
    ws w (fun i=>f i+g i)=ws w f+ws w g := by
  simp only [ws,mul_add,Finset.sum_add_distrib]

theorem ws_dot (w : Fin m → ℝ) (v : Four) (M : Fin m → Four) :
    ws w (fun i=>dotProduct v (M i))=dotProduct v (blend w M) := by
  simp only [ws,dotProduct,blend,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm (w _)]

theorem ws_dot' (w : Fin m → ℝ) (M : Fin m → Four) (v : Four) :
    ws w (fun i=>dotProduct (M i) v)=dotProduct (blend w M) v := by
  simp_rw [dotProduct_comm _ v]
  exact ws_dot w v M

theorem ws_bil (w : Fin m → ℝ) (v : Four) (P : Matrix (Fin 4) (Fin 4) ℝ)
    (M : Fin m → Four) :
    ws w (fun i=>dotProduct v (P.mulVec (M i)))=dotProduct v (P.mulVec (blend w M)) := by
  rw [ws_dot]
  apply congrArg (dotProduct v)
  funext k
  exact ws_dot w (P k) M

def Profile.cross (p : Profile d b) (μ : ℝ) (x : Arg) (N : Four) (D : ℝ) (M : Four) (F : ℝ) :=
  F*(μ*p.A x-dotProduct (p.J x) N-D*(1/8)*p.L x)+
    p.c*(μ*dotProduct p.a N-dotProduct N (p.P.mulVec M)*(1/2))

theorem score_identity (p : Profile d b) (μ : ℝ) (x : Arg)
    {w : Fin m → ℝ} (hw : ∑i,w i=1) (M : Fin m → Four) (D : Fin m → ℝ) :
    ws w (fun j=>ws w (fun k=>p.cross μ x (M j) (D j) (M k) (D k))) =
      p.score μ (ws w D) (blend w M) x := by
  have h (j : Fin m) :
      ws w (fun k=>p.cross μ x (M j) (D j) (M k) (D k)) =
      ws w D*(μ*p.A x-dotProduct (p.J x) (M j)-D j*(1/8)*p.L x)+
        p.c*(μ*dotProduct p.a (M j)-dotProduct (M j) (p.P.mulVec (blend w M))*(1/2)) := by
    unfold Profile.cross
    rw [ws_add,ws_mul',ws_mul,ws_sub,ws_const hw,ws_mul',ws_bil]
  simp_rw [h]
  rw [ws_add,ws_mul,ws_sub,ws_sub,ws_const hw,ws_dot,ws_mul',ws_mul',
    ws_mul,ws_sub,ws_mul,ws_dot,ws_mul',ws_dot']
  unfold Profile.score
  ring

end KuramotoCore.Round12.SectorTrial
end

#print axioms KuramotoCore.Round12.SectorTrial.score_identity
