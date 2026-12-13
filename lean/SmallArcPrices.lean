import SmallArcFlow

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Arc
open Current (Four)

abbrev Rates := Fin 4 → Fin 4 → ℝ
def weigh (w f : Rates) := ∑a,∑e,w a e*f a e
def amount (w : Rates) := ∑a,∑e,w a e

theorem weigh_const (w : Rates) (c : ℝ) :
    weigh w (fun _ _=>c)=amount w*c := by
  simp only [weigh,amount,Finset.sum_mul]

theorem weigh_add (w f g : Rates) :
    weigh w (fun a e=>f a e+g a e)=weigh w f+weigh w g := by
  simp only [weigh,mul_add,Finset.sum_add_distrib]

theorem weigh_sub (w f g : Rates) :
    weigh w (fun a e=>f a e-g a e)=weigh w f-weigh w g := by
  simp only [weigh,mul_sub,Finset.sum_sub_distrib]

theorem weigh_mul (w : Rates) (k : ℝ) (f : Rates) :
    weigh w (fun a e=>k*f a e)=k*weigh w f := by
  simp only [weigh,Finset.mul_sum]
  simp_rw [mul_left_comm k]

theorem weigh_le {w f g : Rates} (hw : ∀a e,0≤w a e) (h : ∀a e,f a e≤g a e) :
    weigh w f≤weigh w g := by
  apply Finset.sum_le_sum
  intro a _
  exact Finset.sum_le_sum (fun e _=>mul_le_mul_of_nonneg_left (h a e) (hw a e))

theorem weigh_nonneg {w f : Rates} (hw : ∀a e,0≤w a e) (h : ∀a e,0≤f a e) :
    0≤weigh w f :=
  Finset.sum_nonneg (fun a _=>Finset.sum_nonneg (fun e _=>mul_nonneg (hw a e) (h a e)))

structure Prices where
  rates : Point → Rates
  cap : Point → Four

structure Prices.Valid (q : Prices) (m : Four) : Prop where
  nonneg : ∀U : Point,U.Valid → ∀a e,0≤q.rates U a e
  budget : ∀U : Point,U.Valid → amount (q.rates U)≤11
  directed : ∀U : Point,U.Valid → ∀k,weigh (q.rates U) (fun a e=>X a e m k)≤q.cap U k

variable {n : ℕ} {P : Fin n → Point} {q : Prices}

def Prices.total (q : Prices) (P : Fin n → Point) : Rates :=
  fun a e=>integ (fun i=>(P i).D*q.rates (P i) a e)

def Prices.fee (q : Prices) (m : Four) (U : Point) :=
  weigh (q.rates U) (fun a e=>F a e m)

def Prices.transfer (q : Prices) (U W : Point) :=
  U.D*W.D*(q.cap U W.i*W.N)

theorem total_nonneg (h : Aligned P) (hq : q.Valid (boxesOf P)) (a e : Fin 4) :
    0≤q.total P a e :=
  int_nonneg (fun i=>mul_nonneg (h.valid i).D_nonneg (hq.nonneg _ (h.valid i) a e))

theorem total_amount (h : Aligned P) (hq : q.Valid (boxesOf P)) :
    amount (q.total P)≤11*V P := by
  unfold amount Prices.total V
  simp_rw [←int_sum]
  rw [←int_mul]
  apply int_le
  intro i
  simp_rw [←Finset.mul_sum]
  rw [mul_comm 11]
  exact mul_le_mul_of_nonneg_left (hq.budget _ (h.valid i)) (h.valid i).D_nonneg

theorem weigh_total (q : Prices) (P : Fin n → Point) (f : Rates) :
    weigh (q.total P) f=integ (fun i=>(P i).D*weigh (q.rates (P i)) f) := by
  simp only [weigh,Prices.total,Finset.mul_sum,int_sum,←mul_assoc,int_mul']

theorem weigh_int (w : Rates) (f : Fin n → Rates) :
    weigh w (fun a e=>integ (fun i=>f i a e))=integ (fun i=>weigh w (f i)) := by
  simp only [weigh,int_sum,int_mul]

theorem weigh_pair (w : Rates) (f : Fin n → Fin n → Rates) :
    pairInt (fun i j=>weigh w (f i j))=weigh w (fun a e=>pairInt (fun i j=>f i j a e)) := by
  simp only [pairInt,weigh,int_sum,int_mul]

theorem transfer_le (h : Aligned P) (hq : q.Valid (boxesOf P)) :
    weigh (q.total P) (flowCost P)≤pairInt (fun i j=>q.transfer (P i) (P j)) := by
  rw [weigh_total]
  unfold flowCost pairInt
  apply int_le
  intro i
  rw [weigh_int _ (fun j a e=>(P j).D*(P j).N*X a e (boxesOf P) (P j).i),←int_mul]
  apply int_le
  intro j
  rw [weigh_mul]
  unfold Prices.transfer
  have he := hq.directed _ (h.valid i) (P j).i
  have h0 := mul_nonneg (h.valid j).D_nonneg (N_range (h.valid j)).1
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he h0)
    (h.valid i).D_nonneg).trans_eq (by ring)

theorem flow_total (h : Aligned P) (hq : q.Valid (boxesOf P)) :
    weigh (q.total P) (fun a e=>F a e (boxesOf P)+flow a e (boxesOf P) (lossM P) (sineM P))≤
      integ (fun i=>(P i).D*q.fee (boxesOf P) (P i))+
      pairInt (fun i j=>q.transfer (P i) (P j))+
      4/100*sumSq (sineM P)+65/10000*(V P)^2 := by
  have he := weigh_le (total_nonneg h hq) (flow_bound h)
  have he' := total_error h.bound (sumSq_nonneg (sineM P)) (total_amount h hq)
  rw [weigh_add,weigh_add,weigh_const,weigh_const] at he
  rw [weigh_add,weigh_total]
  unfold Prices.fee
  linarith only [he,he',transfer_le h hq]

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.flow_total
