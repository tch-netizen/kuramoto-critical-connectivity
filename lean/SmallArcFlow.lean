import SmallArcCurrent

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Arc
open Current (Four)

def sumSq (s : Four) := ∑k,s k^2
def Y (m : Four) (a k : Fin 4) := m a*mark k (a+1)+m (a+1)*mark k a
def X (a e : Fin 4) (m : Four) (k : Fin 4) :=
  (Y m a k+Y m (a+3) k)/2-Y m e k
def dirLoss (m t : Four) (a : Fin 4) := m a*t (a+1)+m (a+1)*t a

theorem sumSq_nonneg (s : Four) : 0≤sumSq s :=
  Finset.sum_nonneg (fun i _=>sq_nonneg (s i))

theorem neighbor_le_sum (f : Four) (hf : ∀i,0≤f i) (i : Fin 4) :
    f i+f (i+1)≤∑k,f k := by
  rw [←Equiv.sum_comp (Equiv.addLeft i),Fin.sum_univ_four]
  simp only [Equiv.coe_addLeft,add_zero]
  linarith only [hf (i+2),hf (i+3)]

theorem neighbor_abs (s : Four) (i : Fin 4) :
    |s i*s (i+1)|≤sumSq s/2 := by
  unfold sumSq
  have h := neighbor_le_sum (fun k=>s k^2) (fun k=>sq_nonneg _) i
  exact abs_le.mpr ⟨by linarith only [h,sq_nonneg (s i+s (i+1))],
    by linarith only [h,sq_nonneg (s i-s (i+1))]⟩

theorem loss_le_dir (m t s : Four) (ht : ∀i,0≤t i) (a : Fin 4) :
    loss m t s a≤dirLoss m t a+sumSq s/2 := by
  unfold loss dirLoss
  linarith only [(abs_le.mp (neighbor_abs s a)).1,mul_nonneg (ht a) (ht (a+1))]

theorem dir_le_loss (m t s : Four) (ht : ∀i,0≤t i) (a : Fin 4)
    {u : ℝ} (hu : ∑i,t i≤u) :
    dirLoss m t a≤loss m t s a+sumSq s/2+u^2/4 := by
  have h := pow_le_pow_left₀ (add_nonneg (ht a) (ht (a+1)))
    ((neighbor_le_sum t ht a).trans hu) 2
  unfold loss dirLoss
  linarith only [(abs_le.mp (neighbor_abs s a)).2,h,sq_nonneg (t a-t (a+1))]

variable {n : ℕ} {P : Fin n → Point}

theorem dirLoss_int (P : Fin n → Point) (m : Four) (a : Fin 4) :
    integ (fun i=>(P i).D*(P i).N*Y m a (P i).i)=dirLoss m (lossM P) a := by
  have he (U : Point) : U.D*U.N*Y m a U.i=
      m a*(mark U.i (a+1)*(U.D*U.N))+m (a+1)*(mark U.i a*(U.D*U.N)) := by
    unfold Y
    ring
  simp only [he,int_add,int_mul]
  rfl

def flowCost (P : Fin n → Point) (a e : Fin 4) :=
  integ (fun i=>(P i).D*(P i).N*X a e (boxesOf P) (P i).i)

theorem flowCost_eq (P : Fin n → Point) (a e : Fin 4) :
    flowCost P a e=(dirLoss (boxesOf P) (lossM P) a+dirLoss (boxesOf P) (lossM P) (a+3))/2-
      dirLoss (boxesOf P) (lossM P) e := by
  unfold flowCost X
  simp only [mul_sub,mul_div_assoc',mul_add,int_sub,int_div,int_add,dirLoss_int]

theorem flow_bound (h : Aligned P) (a e : Fin 4) :
    flow a e (boxesOf P) (lossM P) (sineM P)≤
      flowCost P a e+sumSq (sineM P)+(83/100*V P)^2/4 := by
  rw [flowCost_eq]
  unfold flow
  have hl := loss_le_dir (boxesOf P) (lossM P) (sineM P) h.loss_nonneg
  have hr := dir_le_loss (boxesOf P) (lossM P) (sineM P) h.loss_nonneg e h.loss_le
  linarith only [hl a,hl (a+3),hr]

theorem total_error {u z l : ℝ} (hu' : u≤3382/1000000)
    (hz : 0≤z) (hl : l≤11*u) :
    l*(z+(83/100*u)^2/4)≤4/100*z+65/10000*u^2 := by
  have h := mul_le_mul_of_nonneg_right hl (show 0≤z+(83/100*u)^2/4 by positivity)
  have hz' := mul_le_mul_of_nonneg_right hu' hz
  have hv := mul_le_mul_of_nonneg_right hu' (sq_nonneg u)
  linarith only [h,hz',hv,hz,sq_nonneg u]

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.flow_bound
#print axioms KuramotoCore.Round12.SmallArc.total_error
