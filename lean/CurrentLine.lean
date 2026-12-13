import CurrentPairs

noncomputable section
namespace KuramotoCore.Round12.Current
open Real Hull Arc.Digits

def check (f : Point → E) (i : Index) (u v : E) : Bool :=
  E.check (2^384) 23 23 (f (sectorRay i u v))

def lineCheck (f : Point → E) (i : Index) : Bool :=
  check f i E.x (2*(1+E.x)) &&
  check f i (1+2*E.x) (2*(1+E.x)) &&
  check f i 1 1

theorem line_exists {f : Point → E} {i : Index} (h : lineCheck f i)
    {r : ℝ} (hl : 0≤r) (hu : r≤1) :
    ∃(u v : E) (X : ℝ), 0≤X ∧ 0<E.val X 0 v ∧ E.val X 0 u=r*E.val X 0 v ∧ check f i u v := by
  simp only [lineCheck,Bool.and_eq_true] at h
  rcases hu.eq_or_lt with hr|hr
  · exact ⟨1,1,0,le_rfl,by norm_num,by norm_num [hr],h.2⟩
  rcases lt_or_ge (2*r) 1 with ht|ht
  · let X := 2*r/(1-2*r)
    have hd := sub_pos.mpr ht
    have hx : 0≤X := div_nonneg (by positivity) hd.le
    refine ⟨_,_,X,hx,?_,?_,h.1.1⟩
    · norm_num
      positivity
    · have he : X*(1-2*r)=2*r := div_mul_cancel₀ _ hd.ne'
      norm_num
      linarith only [he]
  · let X := (2*r-1)/(2-2*r)
    have hd : 0<2-2*r := by linarith only [hr]
    have hx : 0≤X := div_nonneg (sub_nonneg.mpr ht) hd.le
    refine ⟨_,_,X,hx,?_,?_,h.1.2⟩
    · norm_num
      positivity
    · have he : X*(2-2*r)=2*r-1 := div_mul_cancel₀ _ hd.ne'
      norm_num
      linarith only [he]

theorem line_nonneg {k : Fin 4} {x : ℝ} (hx : Sector k x) (f : Point → E)
    {d : ℕ} {z : ℝ} (h : ∀s,lineCheck f (k,s))
    (he : ∀t X L,Rep t X 0 x L → E.val X 0 (f t)=L^d*z) :
    0≤z := by
  obtain ⟨s,r,hl,hu,hr⟩ := sector_chart hx
  obtain ⟨u,v,X,hX,hv,hEq,hf⟩ := line_exists (h s) hl hu
  obtain ⟨L,hL,ht⟩ := hr u v X 0 hv hEq
  unfold check at hf
  have hm := E.sound hf hX (le_refl 0)
  rw [he _ _ _ ht] at hm
  exact nonneg_of_mul_nonneg_right hm (by positivity)

theorem degree_nonneg (p : Offer) (h : ∀k s,lineCheck (degree p k) (k,s)) :
    ∀k x,Sector k x → 0≤p.w k x :=
  fun k _ hx=>line_nonneg hx (degree p k) (d:=11) (h k)
    (fun _ _ _ ht=>degree_eq p k ht)

def boxInt (x y z : ℤ) : Fin 4 → ℤ :=
  ![10000+2*x+z,10000+2*y-z,10000-2*x+z,10000-2*y-z]

def row (p : Offer) (k : Fin 4) (μ L x y z : ℤ) (t : Point) :=
  8*zi L*zi p.S*t.d^7+4*zi μ*ev (p.A k) t-
    edot (qrow p k t) (fun j=>zi (boxInt x y z j))

def rowOk (p : Offer) (k : Fin 4) (u μ L x y z : ℝ) :=
  dotProduct (p.q k u) (boxes x y z)-μ*eval (p.A k) u≤2*L*p.S

theorem row_bound (p : Offer) (k : Fin 4) (u : ℝ) (hu : Sector k u)
    (μ L x y z : ℤ) (h : ∀s,lineCheck (row p k μ L x y z) (k,s)) :
    rowOk p k u ((μ:ℝ)/10000) ((L:ℝ)/10000)
      ((x:ℝ)/10000) ((y:ℝ)/10000) ((z:ℝ)/10000) := by
  let b := boxes ((x:ℝ)/10000) ((y:ℝ)/10000) ((z:ℝ)/10000)
  have hw (X : ℝ) : ∀j,E.val X 0 (zi (boxInt x y z j))=40000*b j := by
    intro j
    fin_cases j <;> norm_num [b,boxInt,boxes] <;> ring
  have he (t : Point) (X N : ℝ) (ht : Rep t X 0 u N) :
      E.val X 0 (row p k μ L x y z t)=N^7*
        (8*(L:ℝ)*p.S+4*(μ:ℝ)*eval (p.A k) u-40000*dotProduct (p.q k u) b) := by
    have hq : ∀j,E.val X 0 (qrow p k t j)=N^7*p.q k u j := fun j=>ev_eq ht (p.Q k j)
    simp only [row,E.val_sub,E.val_add,E.val_mul,E.val_pow,E.val_num,val_zi,ht.1,
      ev_eq ht,edot_scaled hq (hw X)]
    norm_num
    ring
  have hh := line_nonneg hu _ h he
  unfold rowOk
  linarith only [hh]

end KuramotoCore.Round12.Current
end

#print axioms KuramotoCore.Round12.Current.degree_nonneg
#print axioms KuramotoCore.Round12.Current.row_bound
