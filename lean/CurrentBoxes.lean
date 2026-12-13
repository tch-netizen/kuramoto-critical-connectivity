import CurrentLine

noncomputable section
namespace KuramotoCore.Round12.Current
open Real Hull

def pick (a b : ℤ) (k : Bool) := if k then b else a

def packed (p : Offer) (a b L : ℤ) (k : Fin 4) (s e i j t : Bool) : Bool :=
  lineCheck (row p k (pick 6929 6930 e) L (pick 0 a i) (pick 0 a j) (pick (-b) b t)) (k,s)

def Covers (p : Offer) (a b L : ℤ) :=
  ∀k s e i j t,packed p a b L k s e i j t=true

def linearRow (v : Four) (w c m x y z : ℝ) :=
  2*(v 0-v 2)*x+2*(v 1-v 3)*y+(v 0-v 1+v 2-v 3)*z+(-4*w)*m≤
    c-(v 0+v 1+v 2+v 3)

theorem row_linear (p : Offer) (k : Fin 4) (u μ L x y z : ℝ) :
    rowOk p k u μ L x y z ↔
    linearRow (p.q k u) (eval (p.A k) u) (8*L*(p.S:ℝ)) μ x y z := by
  unfold rowOk linearRow
  simp only [boxes,dotProduct,Fin.sum_univ_succ]
  change (p.q k u 0*((1+2*x+z)/4)+(p.q k u 1*((1+2*y-z)/4)+
    (p.q k u 2*((1-2*x+z)/4)+(p.q k u 3*((1-2*y-z)/4)+0)))-μ*eval (p.A k) u≤
    2*L*(p.S:ℝ)) ↔ _
  constructor <;> intro h <;> linarith only [h]

theorem select {l h : ℤ} {x : ℝ} (hl : (l:ℝ)/10000≤x)
    (hh : x≤(h:ℝ)/10000) (a : ℝ) :
    ∃k : Bool,a*x≤a*((pick l h k:ℝ)/10000) := by
  rcases le_total 0 a with ha|ha
  · exact ⟨true,mul_le_mul_of_nonneg_left hh ha⟩
  · exact ⟨false,mul_le_mul_of_nonpos_left hl ha⟩

theorem row_of_corners (p : Offer) (k : Fin 4) (u : ℝ) (hu : Sector k u)
    {a b L : ℤ} (h : Covers p a b L)
    {μ x y z : ℝ} (hm : 6929/10000≤μ) (hm' : μ≤6930/10000)
    (hx : 0≤x) (hx' : x≤(a:ℝ)/10000)
    (hy : 0≤y) (hy' : y≤(a:ℝ)/10000) (hz : |z|≤(b:ℝ)/10000) :
    rowOk p k u μ ((L:ℝ)/10000) x y z := by
  let v := p.q k u
  obtain ⟨i,hi⟩ := select (l:=0) (by simpa using hx) hx' (2*(v 0-v 2))
  obtain ⟨j,hj⟩ := select (l:=0) (by simpa using hy) hy' (2*(v 1-v 3))
  obtain ⟨t,ht⟩ := select (l:= -b) (by simpa [neg_div] using (abs_le.mp hz).1)
    (abs_le.mp hz).2 (v 0-v 1+v 2-v 3)
  obtain ⟨e,he⟩ := select (l:=6929) (h:=6930) (x:=μ)
    (by push_cast; exact hm) (by push_cast; exact hm') (-4*eval (p.A k) u)
  have hh := row_bound p k u hu (pick 6929 6930 e) L (pick 0 a i) (pick 0 a j)
    (pick (-b) b t) (fun s=>h k s e i j t)
  rw [row_linear] at hh ⊢
  exact (add_le_add (add_le_add (add_le_add hi hj) ht) he).trans hh

end KuramotoCore.Round12.Current
end

#print axioms KuramotoCore.Round12.Current.row_of_corners
