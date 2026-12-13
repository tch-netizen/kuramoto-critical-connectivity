import ConeDefs

noncomputable section
namespace KuramotoCore.Round12.Cone
open Real Arc.Digits Hull

def cpoly (w : Vec) (t : Point) := edot t.vec (fun i=>zi (w i))

def ep (p : Cert) (t q : Point) : E :=
  bil p.D t.vec q.vec*t.d^5*q.d^5

def ek (p : Cert) (t q : Point) : E :=
  cpoly p.W t*t.d^5*q.d^12+cpoly p.W q*q.d^5*t.d^12+
    (t.s*q.c-t.c*q.s)*(cpoly p.F t*t.d^4*q.d^11-cpoly p.F q*q.d^4*t.d^11)+
    (t.c*q.c+t.s*q.s)*bil p.L (dev t q) (dev t q)*t.d*q.d

def ef (p : Cert) (gap : Bool) (i j : Fin 4) (u v w z : E) : E :=
  let t := ray i u v
  let q := ray j w z
  if gap then ep p t q-ek p t q else ep p t q

variable {t q : Point} {X Y x y L N : ℝ}

theorem rep_cpoly (w : Vec) (ht : Rep t X Y x L) :
    E.val X Y (cpoly w t)=L^7*poly w x := rep_dot w ht

theorem rep_ep (p : Cert) (ht : Rep t X Y x L) (hq : Rep q X Y y N) :
    E.val X Y (ep p t q)=L^12*N^12*p.P x y := by
  simp only [ep,E.val_mul,E.val_pow,ht.1,hq.1,bil_scaled p.D (rep_vec ht) (rep_vec hq),Cert.P]
  ring

theorem rep_ek (p : Cert) (ht : Rep t X Y x L) (hq : Rep q X Y y N) :
    E.val X Y (ek p t q)=L^12*N^12*p.K x y := by
  simp only [ek,E.val_add,E.val_sub,E.val_mul,E.val_pow,ht.1,hq.1,ht.2.1,ht.2.2,
    hq.2.1,hq.2.2,rep_cpoly _ ht,rep_cpoly _ hq,
    bil_scaled p.L (rep_dev ht hq) (rep_dev ht hq),Cert.K,cos_sub,sin_sub]
  ring

def charge (p : Cert) (gap : Bool) (x y : ℝ) : ℝ :=
  if gap then (p.P x y-p.K x y) else p.P x y

theorem rep_ef (p : Cert) (gap : Bool) (i j : Fin 4) (u v w z : E)
    (X Y x y L N : ℝ)
    (ht : Rep (ray i u v) X Y x L) (hq : Rep (ray j w z) X Y y N) :
    E.val X Y (ef p gap i j u v w z)=L^12*N^12*charge p gap x y := by
  cases gap
  · exact rep_ep p ht hq
  · simp only [ef,if_true,E.val_sub,E.val_mul,E.val_num,rep_ep p ht hq,rep_ek p ht hq,charge]
    ring

def target (p : Cert) (gap : Bool) (i j : Fin 4) (x y : ℝ) :=
  E.val x y (ef p gap i j E.x 1 E.y 1)

theorem val_continuous (z : E) : Continuous (fun t : ℝ × ℝ=> E.val t.1 t.2 z) := by
  induction z with
  | x => exact continuous_fst
  | y => exact continuous_snd
  | lit _ => exact continuous_const
  | add _ _ hl hr => exact hl.add hr
  | sub _ _ hl hr => exact hl.sub hr
  | mul _ _ hl hr => exact hl.mul hr

theorem target_continuous (p : Cert) (gap : Bool) (i j : Fin 4) :
    Continuous (Function.uncurry (target p gap i j)) :=
  val_continuous _

theorem target_eval (p : Cert) (gap : Bool) (i j : Fin 4) (u v w z : E)
    (X Y x y : ℝ)
    (hu : E.val X Y u=x*E.val X Y v) (hw : E.val X Y w=y*E.val X Y z) :
    E.val X Y (ef p gap i j u v w z)=(E.val X Y v)^24*(E.val X Y z)^24*target p gap i j x y := by
  unfold target
  rw [rep_ef _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ray_rep i u v X Y x hu) (ray_rep j w z X Y y hw),
    rep_ef _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ray_rep i E.x 1 x y x (by simp))
      (ray_rep j E.y 1 x y y (by simp))]
  simp only [E.val_num,Nat.cast_one,one_pow,one_mul,mul_pow,← pow_mul]
  ring

theorem ef_implements (p : Cert) (gap : Bool) (i j : Fin 4) :
    Implements (ef p gap i j) (target p gap i j) :=
  fun u v w z X Y x y _ _ hu hw=>target_eval p gap i j u v w z X Y x y hu hw

def Safe (p : Cert) (gap : Bool) (i j : Fin 4) :=
  ∀ x y : ℝ, 0≤x → x≤1 → 0≤y → y≤1 → 0≤target p gap i j x y

theorem safe_of_box {p : Cert} {gap : Bool} {i j : Fin 4} {m : ℕ}
    (h : Box (target p gap i j) 0 m 0 m m) : Safe p gap i j := by
  intro x y hx hx' hy hy'
  have hm := Nat.cast_nonneg (α:=ℝ) m
  exact h x y (by rw [Nat.cast_zero]; positivity) (mul_le_of_le_one_right hm hx')
    (by rw [Nat.cast_zero]; positivity) (mul_le_of_le_one_right hm hy')

theorem p_symm (p : Cert) (h : ∀ i j,p.D i j=p.D j i) (x y : ℝ) : p.P x y=p.P y x := by
  unfold Cert.P
  rw [Matrix.dotProduct_mulVec,dotProduct_comm]
  congr 1
  funext i
  simp only [Matrix.vecMul,Matrix.mulVec,dotProduct,castEntries]
  apply Finset.sum_congr rfl
  intro j _
  rw [h j i,mul_comm]

theorem k_symm (D : Cert) (x y : ℝ) : D.K x y=D.K y x := by
  unfold Cert.K
  rw [show y-x=-(x-y) by ring,sin_neg,cos_neg,← neg_sub (c5 x) (c5 y),
    Matrix.mulVec_neg,neg_dotProduct,dotProduct_neg]
  ring

theorem charge_symm (p : Cert) (h : ∀ i j,p.D i j=p.D j i) (g : Bool) (x y : ℝ) :
    charge p g x y=charge p g y x := by
  unfold charge
  rw [p_symm _ h x y,k_symm _ x y]

theorem charge_nonneg (p : Cert) (h : ∀ i j,p.D i j=p.D j i) (g : Bool)
    (hs : ∀i j : Fin 4,i≤j → Safe p g i j) (x y : ℝ) : 0≤charge p g x y := by
  obtain ⟨i,r,hr,hr',hx⟩ := chart x
  obtain ⟨j,s,hs₁,hs₂,hy⟩ := chart y
  rcases le_total i j with h₀|h₀
  · obtain ⟨L,hL,ht⟩ := hx E.x 1 r s (by simp) (by simp)
    obtain ⟨N,hN,hq⟩ := hy E.y 1 r s (by simp) (by simp)
    have he := hs i j h₀ r s hr hr' hs₁ hs₂
    rw [target,rep_ef _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht hq] at he
    exact nonneg_of_mul_nonneg_right he (by positivity)
  · obtain ⟨L,hL,ht⟩ := hy E.x 1 s r (by simp) (by simp)
    obtain ⟨N,hN,hq⟩ := hx E.y 1 s r (by simp) (by simp)
    have he := hs j i h₀ s r hs₁ hs₂ hr hr'
    rw [target,rep_ef _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht hq,charge_symm _ h g y x] at he
    exact nonneg_of_mul_nonneg_right he (by positivity)

theorem signs (p : Cert) (h : ∀i j,p.D i j=p.D j i)
    (h₁ : ∀i j : Fin 4,i≤j → Safe p false i j)
    (h₂ : ∀i j : Fin 4,i≤j → Safe p true i j) :
    (∀x y,0≤p.P x y) ∧ (∀x y,p.K x y≤p.P x y) :=
  ⟨charge_nonneg p h false h₁,fun x y=>sub_nonneg.mp (charge_nonneg p h true h₂ x y)⟩

end KuramotoCore.Round12.Cone
end

#print axioms KuramotoCore.Round12.Cone.signs
