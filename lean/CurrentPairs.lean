import CurrentChart

noncomputable section
namespace KuramotoCore.Round12.Current
open Real Hull Arc.Digits

def code (i : Index) := 2*i.1.val+i.2.toNat

def residue (p : Offer) (g : Bool) (k l : Fin 4) (x y : ℝ) :=
  if g then p.P k l x y-p.K k l x y else p.P k l x y

def form (p : Offer) (g : Bool) (i j : Index) (u v w z : E) :=
  let t := sectorRay i u v
  let q := sectorRay j w z
  let a := totalP p i.1 j.1 t q
  if g then a-totalK p i.1 j.1 t q else a

def test (p : Offer) (g : Bool) (i j : Index) (x y : ℝ) :=
  E.val x y (form p g i j E.x 1 E.y 1)

theorem form_eq (p : Offer) (g : Bool) (i j : Index) (u v w z : E)
    (X Y x y L N : ℝ)
    (ht : Rep (sectorRay i u v) X Y x L) (hq : Rep (sectorRay j w z) X Y y N) :
    E.val X Y (form p g i j u v w z)=L^12*N^12*residue p g i.1 j.1 x y := by
  cases g
  · exact totalP_eq p i.1 j.1 ht hq
  · simp only [form,if_true,E.val_sub,totalP_eq p i.1 j.1 ht hq,totalK_eq p i.1 j.1 ht hq,residue]
    ring

theorem implemented (p : Offer) (g : Bool) (i j : Index) :
    Implements (form p g i j) (test p g i j) := by
  intro u v w z X Y x y _ _ hu hw
  unfold test
  rw [form_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ (sector_rep i u v X Y x hu) (sector_rep j w z X Y y hw),
    form_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ (sector_rep i E.x 1 x y x (by simp))
      (sector_rep j E.y 1 x y y (by simp))]
  simp only [E.val_num,Nat.cast_one,one_pow,one_mul,mul_pow,← pow_mul]
  ring

theorem cont (p : Offer) (g : Bool) (i j : Index) :
    Continuous (Function.uncurry (test p g i j)) := val_continuous _

def Good (p : Offer) (g : Bool) (i j : Index) :=
  ∀ x y : ℝ, 0≤x → x≤1 → 0≤y → y≤1 → 0≤test p g i j x y

theorem from_box {p : Offer} {g : Bool} {i j : Index} {m : ℕ}
    (h : Box (test p g i j) 0 m 0 m m) : Good p g i j := by
  intro x y hx hx' hy hy'
  have hm := Nat.cast_nonneg (α:=ℝ) m
  exact h x y (by rw [Nat.cast_zero]; positivity) (mul_le_of_le_one_right hm hx')
    (by rw [Nat.cast_zero]; positivity) (mul_le_of_le_one_right hm hy')

theorem symmetry (p : Offer) (h : (castEntries p.M).PosSemidef)
    (g : Bool) (k l : Fin 4) (x y : ℝ) :
    residue p g k l x y=residue p g l k y x := by
  let M := castEntries p.M
  have hm : dotProduct (full x) (M.mulVec (full y))=dotProduct (full y) (M.mulVec (full x)) := by
    rw [Matrix.dotProduct_mulVec,dotProduct_comm]
    have hh : M.conjTranspose=M := h.isHermitian
    have he : Matrix.vecMul (full x) M=M.mulVec (full x) := by
      calc
        _ = Matrix.vecMul (full x) M.conjTranspose := by rw [hh]
        _ = _ := by simp only [Matrix.vecMul_conjTranspose,star_trivial]
    rw [he]
  have hp : p.P k l x y=p.P l k y x := by
    unfold Offer.P
    unfold M at hm
    rw [hm]
    ring
  have hk : p.K k l x y=p.K l k y x := by
    unfold Offer.K
    rw [show y-x=-(x-y) by ring,sin_neg,cos_neg,← neg_sub (small x) (small y),
      Matrix.mulVec_neg,neg_dotProduct,dotProduct_neg]
    ring
  rw [residue,residue,hp,hk]

theorem signs (p : Offer) (h : (castEntries p.M).PosSemidef) (g : Bool)
    (hs : ∀i j : Index,code i≤code j → Good p g i j)
    (k l : Fin 4) (x y : ℝ) (hx : Sector k x) (hy : Sector l y) :
    0≤residue p g k l x y := by
  obtain ⟨a,r,hr,hr',hx'⟩ := sector_chart hx
  obtain ⟨b,s,hs₁,hs₂,hy'⟩ := sector_chart hy
  rcases le_total (code (k,a)) (code (l,b)) with h₀|h₀
  · obtain ⟨L,hL,ht⟩ := hx' E.x 1 r s (by simp) (by simp)
    obtain ⟨N,hN,hq⟩ := hy' E.y 1 r s (by simp) (by simp)
    have he := hs _ _ h₀ r s hr hr' hs₁ hs₂
    rw [test,form_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht hq] at he
    exact nonneg_of_mul_nonneg_right he (by positivity)
  · obtain ⟨L,hL,ht⟩ := hy' E.x 1 s r (by simp) (by simp)
    obtain ⟨N,hN,hq⟩ := hx' E.y 1 s r (by simp) (by simp)
    have he := hs _ _ h₀ s r hs₁ hs₂ hr hr'
    rw [test,form_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht hq,symmetry _ h g _ _ y x] at he
    exact nonneg_of_mul_nonneg_right he (by positivity)

theorem valid_of_tests (p : Offer) (hp : 0<p.S) (hF : (castEntries p.G).PosSemidef)
    (hM : (castEntries p.M).PosSemidef) (hw : ∀k x,Sector k x → 0≤p.w k x)
    (hu : ∀i j : Index,code i≤code j → Good p false i j)
    (hk : ∀i j : Index,code i≤code j → Good p true i j) : p.Valid := by
  refine ⟨hp,hF,hM,hw,signs p hM false hu,?_⟩
  intro k l x y hx hy
  exact sub_nonneg.mp (signs p hM true hk k l x y hx hy)

end KuramotoCore.Round12.Current
end

#print axioms KuramotoCore.Round12.Current.implemented
#print axioms KuramotoCore.Round12.Current.valid_of_tests
