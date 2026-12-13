import ArcDefs

noncomputable section
namespace KuramotoCore.Round12.Arc

theorem Point.Valid.DN {P : Point} (h : P.Valid) : P.D*P.N=1-P.u := by
  have hp := h.pos
  unfold D N
  field_simp
  linear_combination P.u*h.circ

theorem Point.Valid.Dz {P : Point} (h : P.Valid) : P.D*P.z=P.x^3 := by
  have hp := h.pos
  unfold D z
  field_simp
  ring

theorem Point.Valid.DQ {P : Point} (h : P.Valid) :
    P.u*(P.D*P.Q)=a*P.u^2*P.x^2-(2/3)*P.x^4 := by
  have hp := h.pos
  unfold D Q z
  field_simp
  ring

theorem Point.Valid.uH {P : Point} (h : P.Valid) :
    P.u*P.H=2*P.x-(8/3)*P.x^3+(24/25)*P.u^2*P.x^3 := by
  have hp := h.pos
  unfold H z
  field_simp
  ring

theorem Point.Valid.uD {P : Point} (h : P.Valid) :
    P.D/P.u=P.x^2 := by
  have hp := h.pos
  unfold D
  field_simp

theorem Point.Valid.D_nonneg {P : Point} (h : P.Valid) : 0≤P.D :=
  mul_nonneg h.pos.le (sq_nonneg _)

theorem C_neg (i : Fin 4) : C (-i)=C i := by
  fin_cases i <;> norm_num [C,Fin.neg_def]

theorem S_neg (i : Fin 4) : S (-i)= -S i := by
  fin_cases i <;> norm_num [S,Fin.neg_def]

theorem alt_neg (i : Fin 4) : alt (-i)=alt i := by
  fin_cases i <;> norm_num [alt,Fin.neg_def]

def baseF (μ : ℝ) (P Q : Point) :=
  (P.Q+2*c+3*rho)/4-μ*p+P.ap*C (Q.i-P.i)/2-P.b*S (Q.i-P.i)+P.am*alt (Q.i-P.i)/4

def liftF (P Q : Point) :=
  P.am*alt (Q.i-P.i)/(2*Q.u)+(P.ap*C (Q.i-P.i)/2-P.b*S (Q.i-P.i))*Q.N

def baseZ (P : Point) (k : Fin 4) : ℝ :=
  ![2*(1+c^2)*P.z-P.b,-P.Q+2-4*c*P.z,0,P.Q-2-4*c*P.z] (k-P.i)

theorem split_Z (P Q : Point) :
    P.Z Q.i=baseZ P Q.i + (P.ap*S (Q.i-P.i)/2+P.b*C (Q.i-P.i)) := by
  unfold Point.Z baseZ
  generalize Q.i-P.i=r
  fin_cases r <;> norm_num [S,C]
  ring

theorem split_cos (i : Fin 4) {P : Point} (hP : P.Valid) :
    2*(FCos i P)^2-1=alt (P.i-i)*(1-2*P.x^2) := by
  unfold FCos
  generalize P.i-i=r
  fin_cases r <;> norm_num [C,S,alt] <;> linarith only [hP.circ]

theorem split_F (μ : ℝ) (P Q : Point) (hQ : Q.Valid) :
    baseF μ P Q=F μ P Q+Q.D*liftF P Q+
      Q.x*(P.ap*S (Q.i-P.i)/2+P.b*C (Q.i-P.i)) := by
  unfold baseF F liftF
  rw [split_cos P.i hQ,FCos,FSin]
  linear_combination (P.b*S (Q.i-P.i)-P.ap*C (Q.i-P.i)/2)*hQ.DN-
    P.am*alt (Q.i-P.i)/2*hQ.uD

theorem split_B (P Q : Point) : B P Q=B0 P Q+liftF P Q+liftF Q P := by
  unfold B liftF
  rw [show P.i-Q.i= -(Q.i-P.i) by abel,alt_neg,C_neg,S_neg]
  ring

end KuramotoCore.Round12.Arc
end

#print axioms KuramotoCore.Round12.Arc.split_F
#print axioms KuramotoCore.Round12.Arc.split_B
