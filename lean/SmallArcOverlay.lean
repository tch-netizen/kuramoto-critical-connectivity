import SmallArcPrices

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Arc
open Current (Four)

/-- A squared distance trial with a degree charge and a force multiplier. -/
structure Field where
  price : Point → ℝ
  force : Point → ℝ
  dist : Point → Point → ℝ

def Field.Valid (b : Field) : Prop :=
  (∀U : Point,U.Valid → 0≤b.price U) ∧
  ∃f g : Point → ℝ,∀U W,b.dist U W=(f U-f W)^2+(g U-g W)^2

def Field.raw (b : Field) (U W : Point) :=
  b.price U+b.price W+sinPair U W*(b.force U-b.force W)+cosPair U W*b.dist U W

def Field.idealCost (b : Field) (U W : Point) :=
  ideal U W*b.raw U W-S7Explicit.mu0*(b.price U+b.price W)

def rent (w : Rates) (U : Point) := weigh w (fun a _=>level a U.i)
def torque (w : Rates) (U : Point) := weigh w (fun a e=>bias a e U.i)
def extra (w : Rates) (U W : Point) := weigh w (fun a e=>staticK a e U W)
def idealExtra (w : Rates) (U W : Point) :=
  ideal U W*extra w U W-S7Explicit.mu0*(rent w U+rent w W)
def Field.clip (b : Field) (w : Rates) (U W : Point) :=
  max (b.raw U W+extra w U W) 0-
    S7Explicit.mu0*(b.price U+rent w U+(b.price W+rent w W))

theorem rent_nonneg {w : Rates} (hw : ∀a e,0≤w a e) (U : Point) : 0≤rent w U :=
  weigh_nonneg hw (fun a _=>level_nonneg a U.i)

theorem extra_nonneg {w : Rates} (hw : ∀a e,0≤w a e) {U W : Point}
    (hu : U.Valid) (ht : W.Valid) (h : W.i-U.i≠2) : 0≤extra w U W :=
  weigh_nonneg hw (fun a e=>static_pos a e hu ht h)

theorem extra_opp {w : Rates} (hw : ∀a e,0≤w a e)
    (ha : amount w≤11*(3382/1000000))
    {U W : Point} (hu : U.Valid) (ht : W.Valid) (h : W.i-U.i=2) :
    extra w U W≤79/1000 := by
  have he := weigh_le hw (fun a e=>static_opp a e hu ht h)
  rw [weigh_const] at he
  unfold extra
  linarith only [he,ha]

theorem extra_field (w : Rates) (U W : Point) :
    extra w U W=rent w U+rent w W+sinPair U W*(torque w U-torque w W) := by
  unfold extra staticK rent torque
  rw [weigh_add,weigh_add,weigh_mul,weigh_sub]

variable {n : ℕ} {P : Fin n → Point}

theorem avg_level (hn : 0<n) (P : Fin n → Point) (a : Fin 4) :
    pairInt (fun i j=>S7Explicit.mu0*(level a (P i).i+level a (P j).i))=
      L*boxesOf P a := by
  simp only [pairInt,int_mul,int_add,int_const hn,level,int_div]
  unfold boxesOf
  linear_combination (integ (fun i=>mark (P i).i a))*mu_scale

theorem idealExtra_eq (w : Rates) (U W : Point) :
    idealExtra w U W=weigh w (fun a e=>ideal U W*staticK a e U W-
      S7Explicit.mu0*(level a U.i+level a W.i)) := by
  unfold idealExtra extra rent
  rw [weigh_sub,weigh_mul,weigh_mul,weigh_add]

theorem avg_extra (h : Aligned P) (w : Rates) :
    pairInt (fun i j=>idealExtra w (P i) (P j))=
      2*weigh w (fun a e=>F a e (boxesOf P)+flow a e (boxesOf P) (lossM P) (sineM P)) := by
  simp only [idealExtra_eq,weigh_pair,pair_sub,static_avg h,avg_level h.size,add_sub_cancel_left,
    weigh_mul]

def paid (b : Field) (R : Point → Point → ℝ) : Prop :=
  ∀(U W : Point),U.Valid → W.Valid →
    35/1000*U.D*W.D≤R U W ∧
    35/1000*U.D*W.D+(if W.i-U.i=2 then 79/1000 else 0)≤R U W+Arc.sign U W*b.raw U W

theorem clip_le {b : Field} {R : Point → Point → ℝ} (hb : paid b R)
    {w : Rates} (hw : ∀a e,0≤w a e) (ha : amount w≤11*(3382/1000000))
    {U W : Point} (hu : U.Valid) (ht : W.Valid) :
    b.clip w U W≤b.idealCost U W+idealExtra w U W+R U W-35/1000*U.D*W.D := by
  obtain ⟨hr,hs⟩ := hb U W hu ht
  unfold Field.clip Field.idealCost idealExtra
  rw [sub_le_iff_le_add,max_le_iff]
  unfold Arc.sign at hs
  by_cases he : W.i-U.i=2
  · simp only [ideal,he,if_true] at hs ⊢
    constructor <;> linarith only [hr,hs,extra_opp hw ha hu ht he]
  · simp only [ideal,if_neg he] at hs ⊢
    constructor <;> linarith only [hr,hs,extra_nonneg hw hu ht he]

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.avg_extra
#print axioms KuramotoCore.Round12.SmallArc.clip_le
