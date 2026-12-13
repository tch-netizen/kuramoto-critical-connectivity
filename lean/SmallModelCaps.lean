import SmallModelSane

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Current (Four)

open Arc SmallSign

open SectorTrial (blend ws ws_mul ws_mul' ws_add ws_sub ws_const ws_pos)

namespace Bounds

structure Holds (b : Bounds) (m : Four) : Prop where
  p1 : 0 < m 1
  p3 : 0 < m 3
  inv1 : 1≤b.i1.val*m 1
  inv3 : 1≤b.i3.val*m 3
  step0 : ∀k,X 0 2 m k≤(b.x0 k).val
  step1 : ∀k,X 1 2 m k≤(b.x1 k).val
  jump1 : ∀k,X 1 1 m k≤(b.y1 k).val*m 1
  jump3 : ∀k,X 3 2 m k≤(b.y3 k).val*m 3

theorem ws_mono {w f g : Four} (hw : ∀i,0≤w i) (h : ∀i,f i≤g i) : ws w f≤ws w g :=
  Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (h i) (hw i))

theorem ws_X (w : Four) (C : Fin 4 → Four) (a e k : Fin 4) :
    ws w (fun i=>X a e (C i) k)=X a e (blend w C) k := by
  simp only [X,Y,blend,div_eq_mul_inv,ws_sub,ws_add,ws_mul']

theorem blend_holds {b : Bounds} {w : Four} {C : Fin 4 → Four}
    (hw : ∀i,0≤w i) (hs : ∑i,w i=1) (h : ∀i,b.Holds (C i)) : b.Holds (blend w C) := by
  refine ⟨ws_pos hw hs (fun i=>(h i).p1),ws_pos hw hs (fun i=>(h i).p3),?_,?_,?_,?_,?_,?_⟩
  · simpa only [ws_const hs,ws_mul,blend] using ws_mono hw (fun i=>(h i).inv1)
  · simpa only [ws_const hs,ws_mul,blend] using ws_mono hw (fun i=>(h i).inv3)
  · intro k
    simpa only [ws_const hs,ws_X] using ws_mono hw (fun i=>(h i).step0 k)
  · intro k
    simpa only [ws_const hs,ws_X] using ws_mono hw (fun i=>(h i).step1 k)
  · intro k
    simpa only [ws_mul,ws_X] using ws_mono hw (fun i=>(h i).jump1 k)
  · intro k
    simpa only [ws_mul,ws_X] using ws_mono hw (fun i=>(h i).jump3 k)

def flag (i j : Fin 4) : Coeff := if i=j then 1 else 0
def yc (m : Fin 4 → Coeff) (a k : Fin 4) :=
  m a*flag k (a+1)+m (a+1)*flag k a
def xc (a e : Fin 4) (m : Fin 4 → Coeff) (k : Fin 4) :=
  (yc m a k+yc m (a+3) k)*Coeff.rat 1 2-yc m e k

theorem xc_val (a e : Fin 4) (m : Fin 4 → Coeff) (k : Fin 4) :
    (xc a e m k).val=X a e (fun i=>(m i).val) k := by
  have hf (i j : Fin 4) : (flag i j).val=mark i j := by
    by_cases h : i=j <;> simp [flag,mark,h]
  norm_num [xc,yc,X,Y,hf]
  ring

def Controls (b : Bounds) (m : Fin 4 → Coeff) :=
  0<(m 1).box.lo ∧ 0<(m 3).box.lo ∧
  0≤(b.i1*m 1-1).box.lo ∧ 0≤(b.i3*m 3-1).box.lo ∧
  ∀k,0≤(b.x0 k-xc 0 2 m k).box.lo ∧ 0≤(b.x1 k-xc 1 2 m k).box.lo ∧
    0≤(b.y1 k*m 1-xc 1 1 m k).box.lo ∧ 0≤(b.y3 k*m 3-xc 3 2 m k).box.lo

instance (b : Bounds) (m : Fin 4 → Coeff) : Decidable (b.Controls m) := by
  unfold Controls
  infer_instance

theorem controls_holds {b : Bounds} {m : Fin 4 → Coeff} (h : b.Controls m) :
    b.Holds (fun i=>(m i).val) := by
  obtain ⟨hp,hq,hi,hj,hx⟩ := h
  have sub {x y : Coeff} (hh : 0≤(x-y).box.lo) : y.val≤x.val := by
    simpa only [Coeff.val_sub,sub_nonneg] using coeff_nonneg hh
  refine ⟨coeff_pos hp,coeff_pos hq,?_,?_,?_,?_,?_,?_⟩
  · simpa using sub hi
  · simpa using sub hj
  · intro k
    simpa only [xc_val] using sub (hx k).1
  · intro k
    simpa only [xc_val] using sub (hx k).2.1
  · intro k
    simpa only [xc_val,Coeff.val_mul] using sub (hx k).2.2.1
  · intro k
    simpa only [xc_val,Coeff.val_mul] using sub (hx k).2.2.2

theorem on_corners {b : Bounds} {i : Fin 12} (h : ∀j,b.Controls (boxCorners i j)) :
    ∀j,b.Holds (corners i j) := by
  intro j
  simpa only [boxCorners_val] using controls_holds (h j)

end Bounds

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.Bounds.blend_holds
#print axioms KuramotoCore.Round12.SmallArc.Bounds.on_corners
