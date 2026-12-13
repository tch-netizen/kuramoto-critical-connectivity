import RaysScale

noncomputable section
namespace KuramotoCore.Round12.Rays
open SectorTrial hiding E
open Current Hull Arc.Digits

variable {X Y x : ℝ} {u : E} (i : Side)

theorem ev_fN (hu : E.val X Y u=x) :
    ∀k,E.val X Y (fN i u k)=tau x^4*fv (atR i x) k := by
  intro k
  let a := atR i x
  fin_cases k
  · change E.val X Y (if i.1.val=0 then 0 else t u^4)=
      tau x^4*(if i.1.val=0 then 0 else 1)
    split <;> simp [ev_t hu]
  · change E.val X Y (ucs i u*t u^2)=tau x^4*(a.S*a.C)
    rw [E.val_mul,E.val_pow,ev_ucs i hu,ev_t hu]
    unfold a
    ring
  · change E.val X Y (s u^2*t u^2)=tau x^4*a.S^2
    rw [E.val_mul,E.val_pow,E.val_pow,ssq i,ev_sn i hu,ev_t hu]
    unfold a
    ring
  · change E.val X Y (eps i*dust u)=tau x^4*(a.sign*a.D)
    rw [E.val_mul,ev_eps i X Y x,ev_dust i hu]
    unfold a
    ring

theorem ev_vN (hu : E.val X Y u=x) (hr : 0<rho x) :
    ∀k,E.val X Y (vN i u k)=fullB x*vv (atR i x) k := by
  intro k
  let a := atR i x
  fin_cases k
  · change E.val X Y (ucs i u*(c u^2-s u^2)*t u^5*den u^3)=
      fullB x*(a.S*a.C*(a.C^2-a.S^2))
    simp only [E.val_mul,E.val_sub,E.val_pow,ev_t hu,ev_den hu,ev_ucs i hu,ev_c i hu,
      ssq i,ev_sn i hu,a,fullB,mid]
    ring
  · exact ev_db i hu
  · change E.val X Y (eps i*dust u*num u*t u^5*den u^2)=fullB x*(a.sign*a.z*a.D)
    simp only [E.val_mul,E.val_pow,ev_t hu,ev_den hu,ev_dust i hu,ev_num i hu hr,
      ev_eps i X Y x,a,fullB,mid]
    ring

theorem ev_beta (hu : E.val X Y u=x) (hr : 0<rho x) :
    ∀k,E.val X Y (beta u k)=rho x^3*bern (atR i x).z k := by
  intro k
  fin_cases k <;> norm_num [beta,bern,ev_num i hu hr,ev_den hu] <;> ring

theorem ev_cs (hu : E.val X Y u=x) :
    E.val X Y (cosN i u)=tau x*(atR i x).cs := by
  have hc := ev_c i hu
  have hs := ev_sn i hu
  obtain ⟨k,d⟩ := i
  fin_cases k <;> norm_num [cosN,Ray.cs,atR] at hc hs ⊢ <;> first | exact hc | exact hs

theorem ev_sine (hu : E.val X Y u=x) :
    E.val X Y (sinN i u)=tau x*(atR i x).sn := by
  have hc := ev_c i hu
  have hs := ev_sn i hu
  obtain ⟨k,d⟩ := i
  fin_cases k <;> norm_num [sinN,Ray.sn,atR] at hc hs ⊢ <;> first | exact hc | exact hs

end KuramotoCore.Round12.Rays
end

#print axioms KuramotoCore.Round12.Rays.ev_fN
#print axioms KuramotoCore.Round12.Rays.ev_vN
#print axioms KuramotoCore.Round12.Rays.ev_beta
