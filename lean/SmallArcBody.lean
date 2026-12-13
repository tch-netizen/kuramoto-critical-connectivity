import SmallArcIdeal

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Arc
open Current (Four)

theorem mark_shift (i j k : Fin 4) : mark j (i+k)=mark (j-i) k := by
  simp only [mark,sub_eq_iff_eq_add']

namespace Trial
variable (t : Trial) {n : ℕ}

def Z (P : Fin n → Point) (k : Fin 4) := integ (fun i=>(P i).D*t.vec (P i) k)
def residue (U W : Point) := U.D*W.D*t.D0 U W

theorem coeff_mark (U : Point) (j : Fin 4) :
    t.coeff U j=mark j U.i*(t.Q U+t.p U)+mark j (U.i+1)*t.right U+
      mark j (U.i+3)*t.left U := by
  have he : mark j U.i=mark (j-U.i) 0 := by simp only [mark,sub_eq_zero]
  rw [he,mark_shift,mark_shift,coeff]
  generalize j-U.i=k
  fin_cases k
  · change t.Q U+t.p U=1*(t.Q U+t.p U)+0*t.right U+0*t.left U
    ring
  · change t.right U=0*(t.Q U+t.p U)+1*t.right U+0*t.left U
    ring
  · change 0=0*(t.Q U+t.p U)+0*t.right U+0*t.left U
    ring
  · change t.left U=0*(t.Q U+t.p U)+0*t.right U+1*t.left U
    ring

theorem avg_coeff (P : Fin n → Point) (U : Point) :
    integ (fun j=>t.coeff U (P j).i)=t.body (boxesOf P) U+L*t.p U := by
  simp only [coeff_mark,int_add,int_mul',body,boxesOf]
  ring

theorem sine_vec (U W : Point) :
    U.D*W.x*t.vec U W.i=∑k,(U.D*t.vec U k)*(mark W.i k*W.x) := by
  conv_lhs => rw [←mark_sum W.i (t.vec U)]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _=>by ring)

theorem avg_vec (P : Fin n → Point) :
    pairInt (fun i j=>(P i).D*(P j).x*t.vec (P i) (P j).i)=dotProduct (sineM P) (t.Z P) := by
  simp only [pairInt,sine_vec,int_sum,int_mul,int_mul']
  rw [dotProduct_comm]
  rfl

theorem sine_mat (U W : Point) :
    U.x*W.x*t.Gmat U.i W.i=∑i,∑j,(mark U.i i*U.x*t.Gmat i j)*(mark W.i j*W.x) := by
  simp only [mark]
  simp [ite_mul,mul_ite]
  ring

theorem avg_mat (P : Fin n → Point) :
    pairInt (fun i j=>(P i).x*(P j).x*t.Gmat (P i).i (P j).i)=bil t.Gmat (sineM P) (sineM P) := by
  simp only [pairInt,sine_mat,int_sum,int_mul,int_mul']
  rfl

theorem avg_part (P : Fin n → Point) :
    pairInt (fun i j=>t.part (P i) (P j))=
      integ (fun i=>(P i).D*t.body (boxesOf P) (P i))+
      L*integ (fun i=>t.field.price (P i))+
      pairInt (fun i j=>t.residue (P i) (P j))+
      dotProduct (sineM P) (t.Z P)-bil t.Gmat (sineM P) (sineM P) := by
  have hh : pairInt (fun i j=>(P i).D*t.coeff (P i) (P j).i)=
      integ (fun i=>(P i).D*t.body (boxesOf P) (P i))+L*integ (fun i=>t.field.price (P i)) := by
    simp only [pairInt,int_mul,avg_coeff,mul_add,int_add]
    congr 1
    rw [←int_mul]
    exact int_congr (fun i=>by change _=L*(t.p _*_); ring)
  simp only [part,pair_sub,pair_add,avg_vec,avg_mat,hh,residue]

theorem ideal_total (ht : t.Sane) {P : Fin n → Point} (h : Aligned P) :
    pairInt (fun i j=>t.field.idealCost (P i) (P j))=
      2*(integ (fun i=>(P i).D*t.body (boxesOf P) (P i))+
      pairInt (fun i j=>t.residue (P i) (P j))+
      dotProduct (sineM P) (t.Z P)-bil t.Gmat (sineM P) (sineM P)) := by
  have h1 : pairInt (fun i j=>S7Explicit.mu0*(t.field.price (P i)+t.field.price (P j)))=
      2*L*integ (fun i=>t.field.price (P i)) := by
    simp only [pairInt,int_mul,int_add,int_const h.size]
    linear_combination 2*integ (fun i=>t.field.price (P i))*mu_scale
  simp only [Field.idealCost,pair_sub,h1,ideal_raw t ht (h.valid _) (h.valid _),pair_add]
  rw [pair_rev (fun i j=>t.part (P i) (P j)),avg_part]
  ring

end Trial
end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.Trial.ideal_total
