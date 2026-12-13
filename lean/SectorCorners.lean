import SectorWeights

noncomputable section
namespace KuramotoCore.Round12.SectorTrial
open Current

def slab (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀u : ℝ,0≤u → u≤1 → f ((1-u)*a+u*b)=(1-u)*f a+u*f b

def AffineNode (a b : ℝ) (F : ℝ → Point) :=
  slab (fun D=>(F D).x) a b ∧ slab (fun D=>(F D).y) a b ∧ slab (fun D=>(F D).z) a b

def heights (a b : ℝ) (j : Fin 8) : ℝ := if j.val<4 then a else b

def onGrid (a b : ℝ) (F : Fin 4 → ℝ → Point) (j : Fin 8) :=
  F ⟨j.val%4,by omega⟩ (heights a b j)

def asMass (x : Point) := boxes x.x x.y x.z

theorem ws_coords {w : Fin 8 → ℝ} (hs : ∑i,w i=1) (p : Fin 8 → Point) :
    blend w (fun i=>asMass (p i))=
      boxes (ws w (fun i=>(p i).x)) (ws w (fun i=>(p i).y)) (ws w (fun i=>(p i).z)) := by
  funext k
  unfold blend asMass
  fin_cases k
  · change ws w (fun i=>(1+2*(p i).x+(p i).z)/4)=(_+_+_)/4
    simp only [div_eq_mul_inv,ws_mul',ws_add,ws_mul,ws_const hs]
  · change ws w (fun i=>(1+2*(p i).y-(p i).z)/4)=(_+_-_)/4
    simp only [div_eq_mul_inv,ws_mul',ws_sub,ws_add,ws_mul,ws_const hs]
  · change ws w (fun i=>(1-2*(p i).x+(p i).z)/4)=(_-_+_)/4
    simp only [div_eq_mul_inv,ws_mul',ws_add,ws_sub,ws_mul,ws_const hs]
  · change ws w (fun i=>(1-2*(p i).y-(p i).z)/4)=(_-_-_)/4
    simp only [div_eq_mul_inv,ws_mul',ws_sub,ws_mul,ws_const hs]

theorem grid_heights (a b u : ℝ) {w : Four} (hs : ∑i,w i=1) :
    ws (alpha w ![1-u,u]) (heights a b)=(1-u)*a+u*b := by
  rw [weight_order]
  have h (i : Fin 4) : ws ![1-u,u] (fun j=>heights a b (slot i j))=(1-u)*a+u*b := by
    unfold ws
    rw [Fin.sum_univ_two]
    fin_cases i <;> rfl
  simp_rw [h,ws_const hs]

theorem grid_average (a b : ℝ) {u : ℝ} (hu : 0≤u) (hu' : u≤1)
    (w : Four) (F : Fin 4 → ℝ → Point) (g : Point → ℝ)
    (hf : ∀i,slab (fun D=>g (F i D)) a b) :
    ws (alpha w ![1-u,u]) (fun j=>g (onGrid a b F j))=
      ws w (fun i=>g (F i ((1-u)*a+u*b))) := by
  rw [weight_order]
  apply congrArg (ws w)
  funext i
  refine Eq.trans ?_ (hf i u hu hu').symm
  unfold ws
  rw [Fin.sum_univ_two]
  fin_cases i <;> rfl

end KuramotoCore.Round12.SectorTrial
end

#print axioms KuramotoCore.Round12.SectorTrial.grid_average
