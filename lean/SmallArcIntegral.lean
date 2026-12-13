import SmallArcCells
import ArcGauge
import ArcSolo
import ArcPhysical
import TangentCapacity

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Arc Quartic
open Current (Four)

variable {n : ℕ}

def integ (f : Fin n → ℝ) := N*av f
def pairInt (f : Fin n → Fin n → ℝ) := integ (fun i=>integ (f i))

theorem mu_scale : S7Explicit.mu0*N=L := by
  have he : S7Explicit.mu0=L/N := QuarterKernel.WeakTangent.exact_density
  rw [he,div_mul_cancel₀ _ N_pos.ne']

theorem int_congr {f g : Fin n → ℝ} (h : ∀i,f i=g i) : integ f=integ g :=
  congrArg integ (funext h)

theorem int_le {f g : Fin n → ℝ} (h : ∀i,f i≤g i) : integ f ≤ integ g :=
  mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _=>h i)) (Nat.cast_nonneg n)) N_pos.le

theorem int_nonneg {f : Fin n → ℝ} (h : ∀i,0≤f i) : 0 ≤ integ f :=
  mul_nonneg N_pos.le (av_nonneg h)

theorem int_const (hn : 0<n) (c : ℝ) : integ (n:=n) (fun _=>c)=N*c := by
  rw [integ,av_const hn]

theorem int_add (f g : Fin n → ℝ) :
    integ (fun i=>f i+g i)=integ f+integ g := by
  simp only [integ,av_add,mul_add]

theorem int_sub (f g : Fin n → ℝ) :
    integ (fun i=>f i-g i)=integ f-integ g := by
  simp only [integ,av_sub,mul_sub]

theorem int_neg (f : Fin n → ℝ) :
    integ (fun i=> -f i)= -integ f := by
  simp only [integ,av,Finset.sum_neg_distrib,neg_div,mul_neg]

theorem int_mul (k : ℝ) (f : Fin n → ℝ) : integ (fun i=>k*f i)=k*integ f := by
  simp only [integ,av_mul]
  ring

theorem int_mul' (f : Fin n → ℝ) (k : ℝ) : integ (fun i=>f i*k)=integ f*k := by
  simp only [integ,av_mul']
  ring

theorem int_div (f : Fin n → ℝ) (k : ℝ) : integ (fun i=>f i/k)=integ f/k := by
  simp only [div_eq_mul_inv,int_mul']

theorem int_sum {ι : Type} [Fintype ι] (f : Fin n → ι → ℝ) :
    integ (fun i=>∑j,f i j)=∑j,integ (fun i=>f i j) := by
  unfold integ av
  rw [Finset.sum_comm,Finset.sum_div,Finset.mul_sum]

theorem int_comm (f : Fin n → Fin n → ℝ) :
    integ (fun i=>integ (f i))=integ (fun j=>integ (fun i=>f i j)) := by
  simp only [integ,av_mul]
  rw [av_comm f]

theorem pair_congr {f g : Fin n → Fin n → ℝ} (h : ∀i j,f i j=g i j) :
    pairInt f=pairInt g := int_congr (fun i=>int_congr (h i))

theorem pair_le {f g : Fin n → Fin n → ℝ} (h : ∀i j,f i j≤g i j) :
    pairInt f≤pairInt g := int_le (fun i=>int_le (h i))

theorem pair_rev (f : Fin n → Fin n → ℝ) :
    pairInt (fun i j=>f j i)=pairInt f := (int_comm f).symm

theorem pair_add (f g : Fin n → Fin n → ℝ) :
    pairInt (fun i j=>f i j+g i j)=pairInt f+pairInt g := by
  simp only [pairInt,int_add]

theorem pair_sub (f g : Fin n → Fin n → ℝ) :
    pairInt (fun i j=>f i j-g i j)=pairInt f-pairInt g := by
  simp only [pairInt,int_sub]

theorem pair_mul (k : ℝ) (f : Fin n → Fin n → ℝ) :
    pairInt (fun i j=>k*f i j)=k*pairInt f := by
  simp only [pairInt,int_mul]

theorem pair_div (f : Fin n → Fin n → ℝ) (k : ℝ) :
    pairInt (fun i j=>f i j/k)=pairInt f/k := by
  simp only [pairInt,int_div]

theorem pair_sum {ι : Type} [Fintype ι] (f : Fin n → Fin n → ι → ℝ) :
    pairInt (fun i j=>∑k,f i j k)=∑k,pairInt (fun i j=>f i j k) := by
  simp only [pairInt,int_sum]

theorem pair_sep (f g : Fin n → ℝ) :
    pairInt (fun i j=>f i*g j)=integ f*integ g := by
  simp only [pairInt,int_mul,int_mul']

def mark (i j : Fin 4) : ℝ := if i=j then 1 else 0

theorem mark_id (i j : Fin 4) : mark i j=Current.label i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem mark_nonneg (i j : Fin 4) : 0 ≤ mark i j := by
  unfold mark
  split <;> norm_num

theorem mark_sum (i : Fin 4) (f : Four) : (∑j,mark i j*f j)=f i := by
  simp [mark]

theorem mark_total (i : Fin 4) : ∑j,mark i j=1 := by
  simp [mark]

def boxesOf (P : Fin n → Point) (k : Fin 4) := integ (fun i=>mark (P i).i k)
def groupInt (P : Fin n → Point) (f : Point → ℝ) (k : Fin 4) :=
  integ (fun i=>mark (P i).i k*f (P i))

theorem boxes_eq (P : Fin n → Point) :
    boxesOf P=fun k=>N*Current.mass (fun i=>(P i).i) k := by
  funext k
  simp only [boxesOf,integ,mark_id,Current.mass,Current.mean]

theorem group_sum (P : Fin n → Point) (f : Point → ℝ) :
    ∑k,groupInt P f k=integ (fun i=>f (P i)) := by
  unfold groupInt
  rw [←int_sum]
  simp only [←Finset.sum_mul,mark_total,one_mul]

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.mu_scale
#print axioms KuramotoCore.Round12.SmallArc.group_sum
