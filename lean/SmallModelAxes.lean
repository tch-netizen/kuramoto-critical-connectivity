import SmallModelRoot

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Current (Four)

open SmallSign

open QuarterKernel WeakTangent

def axialF : Coeff := -4*qCoeff^2*wCoeff-4*qCoeff^2+4
def axialE : Coeff := -2*(qCoeff+1)^2*wCoeff

def aCoeff : Coeff :=
  ratioCoeff A (-(axialF+axialE)) (axialF-axialE)
    1015926380799615343100000 1015926380799615343150000
    (by norm_num [axialF,axialE,qCoeff_val,wCoeff_val,A,criticalA,criticalB,
      sineDual,cosineDual,fSlope,eSlope,w]) (by decide +kernel)

theorem aCoeff_val : aCoeff.val=A := rfl

def axCoeff : Coeff :=
  ratioCoeff (2*A/(A+1)) (2*aCoeff) (aCoeff+1)
    1007900278974125115900000 1007900278974125116100000
    (by norm_num [aCoeff_val]) (by decide +kernel)

def ayCoeff : Coeff :=
  ratioCoeff (2/(A+1)) 2 (aCoeff+1)
    992099721025874883900000 992099721025874884100000
    (by norm_num [aCoeff_val]) (by decide +kernel)

def kZeroCoeff : Coeff :=
  ratioCoeff K0 (2*(dCoeff-(1-dCoeff)*iwCoeff)) 1
    1400668360693552702400000 1400668360693552702600000
    (by norm_num [dCoeff_val,iwCoeff_val,K0,criticalK0,d,w,div_eq_mul_inv])
    (by decide +kernel)

def kOneCoeff : Coeff :=
  ratioCoeff K1 ((1-dCoeff)*wCoeff) 1
    244300746606821008100000 244300746606821008200000
    (by norm_num [dCoeff_val,wCoeff_val,K1,criticalK1,d,w]) (by decide +kernel)

def kCCoeff : Coeff :=
  ratioCoeff KC (2*dCoeff-(1-dCoeff)*wCoeff) 1
    1406268420337977794400000 1406268420337977794500000
    (by norm_num [dCoeff_val,wCoeff_val,KC,criticalKC,d,w]) (by decide +kernel)

def axesKX : Fin 4 → Coeff := ![0,-kCCoeff,0,kCCoeff]
def axesKY : Fin 4 → Coeff := ![kZeroCoeff,-kOneCoeff,Coeff.rat (-6) 5,-kOneCoeff]

theorem axesKX_val : (fun i=>(axesKX i).val)=criticalAxes.kx := by
  funext i
  fin_cases i <;> norm_num [axesKX,criticalAxes,kCCoeff,ratioCoeff]

theorem axesKY_val : (fun i=>(axesKY i).val)=criticalAxes.ky := by
  funext i
  fin_cases i <;> norm_num [axesKY,criticalAxes,kZeroCoeff,kOneCoeff,ratioCoeff]

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.aCoeff_val
#print axioms KuramotoCore.Round12.SmallArc.axesKX_val
#print axioms KuramotoCore.Round12.SmallArc.axesKY_val
