import RaysForm

noncomputable section
namespace KuramotoCore.Round12.Rays
open SectorTrial hiding E
open Current Hull Arc.Digits

def tau (x : ℝ) := 1+x^2
def rho (x : ℝ) := 1-x^2+2*(2*x)
def mid (x : ℝ) := tau x ^8*rho x ^3
def fullB (x : ℝ) := tau x*mid x

variable {X Y x : ℝ} {u : E} (i : Side)

theorem tau_pos (r : ℝ) : 0<tau r := by unfold tau; positivity

theorem rho_pos (h : 0≤x) (hh : x≤20711/50000) : 0<rho x := by
  unfold rho
  nlinarith only [h,hh]

theorem fullB_pos (h : 0≤x) (hh : x≤20711/50000) : 0<fullB x := by
  have ht := tau_pos x
  have hr := rho_pos h hh
  unfold fullB mid
  positivity

theorem ev_t (hu : E.val X Y u=x) : E.val X Y (t u)=tau x := by
  simp [t,tau,hu]

theorem ev_den (hu : E.val X Y u=x) : E.val X Y (den u)=rho x := by
  simp [den,rho,c,s,hu]

theorem ev_b (hu : E.val X Y u=x) : E.val X Y (b u)=mid x := by
  simp only [b,E.val_mul,E.val_pow,ev_t hu,ev_den hu,mid]

theorem ev_big (hu : E.val X Y u=x) : E.val X Y (big u)=fullB x := by
  rw [big,E.val_mul,ev_t hu,ev_b hu,fullB]

theorem ev_c (hu : E.val X Y u=x) : E.val X Y (c u)=tau x*(atR i x).C := by
  simp only [c,E.val_sub,E.val_pow,E.val_num,hu,atR,Ray.C,←show tau x=1+x^2 from rfl]
  rw [mul_div_cancel₀ _ (tau_pos x).ne']
  norm_num

theorem ev_eps (X Y x : ℝ) : E.val X Y (eps i)=(atR i x).sign := by
  obtain ⟨k,d⟩ := i
  cases d <;> norm_num [eps,atR,Ray.sign]

theorem ev_sn (hu : E.val X Y u=x) : E.val X Y (sn i u)=tau x*(atR i x).S := by
  rw [sn,E.val_mul,ev_eps i X Y x,s,E.val_mul,E.val_num,hu]
  change _=tau x*((atR i x).sign*(2*x/tau x))
  rw [mul_left_comm (tau x),mul_div_cancel₀ _ (tau_pos x).ne']
  norm_num

theorem ev_num (hu : E.val X Y u=x) (hr : 0<rho x) :
    E.val X Y (num u)=rho x*(atR i x).z := by
  change _=rho x*(3*(2*x)/rho x)
  rw [mul_div_cancel₀ _ hr.ne']
  norm_num [num,s,hu]

theorem ev_ucs (hu : E.val X Y u=x) :
    E.val X Y (ucs i u)=tau x^2*((atR i x).S*(atR i x).C) := by
  rw [ucs,E.val_mul,ev_c i hu,ev_sn i hu]
  ring

theorem ssq (u : E) (X Y : ℝ) : E.val X Y (s u)^2=E.val X Y (sn i u)^2 := by
  obtain ⟨k,d⟩ := i
  cases d <;> norm_num [sn,eps]

theorem ev_dust (hu : E.val X Y u=x) :
    E.val X Y (dust u)=tau x^4*(atR i x).D := by
  rw [dust,E.val_pow,E.val_mul,mul_pow,ssq i,ev_sn i hu,ev_c i hu,Ray.D]
  ring

theorem ev_db (hu : E.val X Y u=x) :
    E.val X Y (db u)=fullB x*(atR i x).D := by
  simp only [db,E.val_mul,E.val_pow,ev_t hu,ev_den hu,ev_dust i hu,fullB,mid]
  ring

end KuramotoCore.Round12.Rays
end

#print axioms KuramotoCore.Round12.Rays.ev_db
