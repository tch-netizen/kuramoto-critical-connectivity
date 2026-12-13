import RootMass1Coefficients
import RootCriticalZeros1

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootMass1
open RootAlgebraicIntervals

noncomputable def gramCoefficients : Fin 4→Fin 10→ℝ := ![![(4627129/100000000000000),(-371939/3125000000000),0,(-364853/10000000000000),(138338619721/100000000000000),0,(27151547/50000000000000),0,0,(1473037/50000000000000)],![(784328359/50000000000000),(493833217/50000000000000),0,(-2424683551/10000000000000),(158968241/100000000000000),0,(-1921024903/25000000000000),0,0,(94326551253/100000000000000)],![(6199209931549/50000000000000),(-1323933123/50000000000000),0,(-6075982083/1250000000000),(220277961/100000000000000),0,(25745561/50000000000000),0,0,(4779128443/100000000000000)],![(12877531573/50000000000000),(18368676797/25000000000000),(-222670868289/50000000000000),(-1966139707/25000000000000),(439321921337/12500000000000),(-39769461987/6250000000000),(-563160909/5000000000000),(963009022823/50000000000000),(1359779361/2000000000000),(604757267/100000000000000)]]

set_option maxHeartbeats 4000000 in
theorem gramCoefficients_eq (i : Fin 4) (m : Fin 10) :
    gramCoefficients i m=matrixCoefficients (gramMatrix (remainderGram i)) m := by
  fin_cases i <;> fin_cases m
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((4627129/100000000000000):ℝ)=(0:ℝ)*(0:ℝ)+(((717/10000000):ℝ)*((717/10000000):ℝ)+(((507/2500000):ℝ)*((507/2500000):ℝ)+((-1/625000):ℝ)*((-1/625000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((-371939/3125000000000):ℝ)=((0:ℝ)*(0:ℝ)+(((717/10000000):ℝ)*(0:ℝ)+(((507/2500000):ℝ)*(0:ℝ)+((-1/625000):ℝ)*((371939/10000000):ℝ))))+((0:ℝ)*(0:ℝ)+((0:ℝ)*((717/10000000):ℝ)+((0:ℝ)*((507/2500000):ℝ)+((371939/10000000):ℝ)*((-1/625000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=((0:ℝ)*(0:ℝ)+(((717/10000000):ℝ)*(0:ℝ)+(((507/2500000):ℝ)*(0:ℝ)+((-1/625000):ℝ)*(0:ℝ))))+((0:ℝ)*(0:ℝ)+((0:ℝ)*((717/10000000):ℝ)+((0:ℝ)*((507/2500000):ℝ)+(0:ℝ)*((-1/625000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((-364853/10000000000000):ℝ)=((0:ℝ)*(0:ℝ)+(((717/10000000):ℝ)*((1123/10000000):ℝ)+(((507/2500000):ℝ)*((-81/625000):ℝ)+((-1/625000):ℝ)*((73/10000000):ℝ))))+((0:ℝ)*(0:ℝ)+(((1123/10000000):ℝ)*((717/10000000):ℝ)+(((-81/625000):ℝ)*((507/2500000):ℝ)+((73/10000000):ℝ)*((-1/625000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((138338619721/100000000000000):ℝ)=(0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+((371939/10000000):ℝ)*((371939/10000000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+((371939/10000000):ℝ)*(0:ℝ))))+((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+(0:ℝ)*((371939/10000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((27151547/50000000000000):ℝ)=((0:ℝ)*(0:ℝ)+((0:ℝ)*((1123/10000000):ℝ)+((0:ℝ)*((-81/625000):ℝ)+((371939/10000000):ℝ)*((73/10000000):ℝ))))+((0:ℝ)*(0:ℝ)+(((1123/10000000):ℝ)*(0:ℝ)+(((-81/625000):ℝ)*(0:ℝ)+((73/10000000):ℝ)*((371939/10000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=(0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+(0:ℝ)*(0:ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=((0:ℝ)*(0:ℝ)+((0:ℝ)*((1123/10000000):ℝ)+((0:ℝ)*((-81/625000):ℝ)+(0:ℝ)*((73/10000000):ℝ))))+((0:ℝ)*(0:ℝ)+(((1123/10000000):ℝ)*(0:ℝ)+(((-81/625000):ℝ)*(0:ℝ)+((73/10000000):ℝ)*(0:ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((1473037/50000000000000):ℝ)=(0:ℝ)*(0:ℝ)+(((1123/10000000):ℝ)*((1123/10000000):ℝ)+(((-81/625000):ℝ)*((-81/625000):ℝ)+((73/10000000):ℝ)*((73/10000000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((784328359/50000000000000):ℝ)=(0:ℝ)*(0:ℝ)+(((-3/10000000):ℝ)*((-3/10000000):ℝ)+(((-637/2000000):ℝ)*((-637/2000000):ℝ)+((-19739/5000000):ℝ)*((-19739/5000000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((493833217/50000000000000):ℝ)=((0:ℝ)*(0:ℝ)+(((-3/10000000):ℝ)*((1571/10000000):ℝ)+(((-637/2000000):ℝ)*((1/1000000):ℝ)+((-19739/5000000):ℝ)*((-1251/1000000):ℝ))))+((0:ℝ)*(0:ℝ)+(((1571/10000000):ℝ)*((-3/10000000):ℝ)+(((1/1000000):ℝ)*((-637/2000000):ℝ)+((-1251/1000000):ℝ)*((-19739/5000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=((0:ℝ)*(0:ℝ)+(((-3/10000000):ℝ)*(0:ℝ)+(((-637/2000000):ℝ)*(0:ℝ)+((-19739/5000000):ℝ)*(0:ℝ))))+((0:ℝ)*(0:ℝ)+((0:ℝ)*((-3/10000000):ℝ)+((0:ℝ)*((-637/2000000):ℝ)+(0:ℝ)*((-19739/5000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((-2424683551/10000000000000):ℝ)=((0:ℝ)*(0:ℝ)+(((-3/10000000):ℝ)*((1/156250):ℝ)+(((-637/2000000):ℝ)*((-409/10000000):ℝ)+((-19739/5000000):ℝ)*((153563/5000000):ℝ))))+((0:ℝ)*(0:ℝ)+(((1/156250):ℝ)*((-3/10000000):ℝ)+(((-409/10000000):ℝ)*((-637/2000000):ℝ)+((153563/5000000):ℝ)*((-19739/5000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((158968241/100000000000000):ℝ)=(0:ℝ)*(0:ℝ)+(((1571/10000000):ℝ)*((1571/10000000):ℝ)+(((1/1000000):ℝ)*((1/1000000):ℝ)+((-1251/1000000):ℝ)*((-1251/1000000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=((0:ℝ)*(0:ℝ)+(((1571/10000000):ℝ)*(0:ℝ)+(((1/1000000):ℝ)*(0:ℝ)+((-1251/1000000):ℝ)*(0:ℝ))))+((0:ℝ)*(0:ℝ)+((0:ℝ)*((1571/10000000):ℝ)+((0:ℝ)*((1/1000000):ℝ)+(0:ℝ)*((-1251/1000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((-1921024903/25000000000000):ℝ)=((0:ℝ)*(0:ℝ)+(((1571/10000000):ℝ)*((1/156250):ℝ)+(((1/1000000):ℝ)*((-409/10000000):ℝ)+((-1251/1000000):ℝ)*((153563/5000000):ℝ))))+((0:ℝ)*(0:ℝ)+(((1/156250):ℝ)*((1571/10000000):ℝ)+(((-409/10000000):ℝ)*((1/1000000):ℝ)+((153563/5000000):ℝ)*((-1251/1000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=(0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+(0:ℝ)*(0:ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=((0:ℝ)*(0:ℝ)+((0:ℝ)*((1/156250):ℝ)+((0:ℝ)*((-409/10000000):ℝ)+(0:ℝ)*((153563/5000000):ℝ))))+((0:ℝ)*(0:ℝ)+(((1/156250):ℝ)*(0:ℝ)+(((-409/10000000):ℝ)*(0:ℝ)+((153563/5000000):ℝ)*(0:ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((94326551253/100000000000000):ℝ)=(0:ℝ)*(0:ℝ)+(((1/156250):ℝ)*((1/156250):ℝ)+(((-409/10000000):ℝ)*((-409/10000000):ℝ)+((153563/5000000):ℝ)*((153563/5000000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((6199209931549/50000000000000):ℝ)=(0:ℝ)*(0:ℝ)+(((-19/2500000):ℝ)*((-19/2500000):ℝ)+(((-1/10000000):ℝ)*((-1/10000000):ℝ)+((3521139/10000000):ℝ)*((3521139/10000000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((-1323933123/50000000000000):ℝ)=((0:ℝ)*(0:ℝ)+(((-19/2500000):ℝ)*((-1/2500000):ℝ)+(((-1/10000000):ℝ)*((-14837/10000000):ℝ)+((3521139/10000000):ℝ)*((-47/1250000):ℝ))))+((0:ℝ)*(0:ℝ)+(((-1/2500000):ℝ)*((-19/2500000):ℝ)+(((-14837/10000000):ℝ)*((-1/10000000):ℝ)+((-47/1250000):ℝ)*((3521139/10000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=((0:ℝ)*(0:ℝ)+(((-19/2500000):ℝ)*(0:ℝ)+(((-1/10000000):ℝ)*(0:ℝ)+((3521139/10000000):ℝ)*(0:ℝ))))+((0:ℝ)*(0:ℝ)+((0:ℝ)*((-19/2500000):ℝ)+((0:ℝ)*((-1/10000000):ℝ)+(0:ℝ)*((3521139/10000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((-6075982083/1250000000000):ℝ)=((0:ℝ)*(0:ℝ)+(((-19/2500000):ℝ)*((-3867/10000000):ℝ)+(((-1/10000000):ℝ)*((3/2000000):ℝ)+((3521139/10000000):ℝ)*((-69023/10000000):ℝ))))+((0:ℝ)*(0:ℝ)+(((-3867/10000000):ℝ)*((-19/2500000):ℝ)+(((3/2000000):ℝ)*((-1/10000000):ℝ)+((-69023/10000000):ℝ)*((3521139/10000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((220277961/100000000000000):ℝ)=(0:ℝ)*(0:ℝ)+(((-1/2500000):ℝ)*((-1/2500000):ℝ)+(((-14837/10000000):ℝ)*((-14837/10000000):ℝ)+((-47/1250000):ℝ)*((-47/1250000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=((0:ℝ)*(0:ℝ)+(((-1/2500000):ℝ)*(0:ℝ)+(((-14837/10000000):ℝ)*(0:ℝ)+((-47/1250000):ℝ)*(0:ℝ))))+((0:ℝ)*(0:ℝ)+((0:ℝ)*((-1/2500000):ℝ)+((0:ℝ)*((-14837/10000000):ℝ)+(0:ℝ)*((-47/1250000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((25745561/50000000000000):ℝ)=((0:ℝ)*(0:ℝ)+(((-1/2500000):ℝ)*((-3867/10000000):ℝ)+(((-14837/10000000):ℝ)*((3/2000000):ℝ)+((-47/1250000):ℝ)*((-69023/10000000):ℝ))))+((0:ℝ)*(0:ℝ)+(((-3867/10000000):ℝ)*((-1/2500000):ℝ)+(((3/2000000):ℝ)*((-14837/10000000):ℝ)+((-69023/10000000):ℝ)*((-47/1250000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=(0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+(0:ℝ)*(0:ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=((0:ℝ)*(0:ℝ)+((0:ℝ)*((-3867/10000000):ℝ)+((0:ℝ)*((3/2000000):ℝ)+(0:ℝ)*((-69023/10000000):ℝ))))+((0:ℝ)*(0:ℝ)+(((-3867/10000000):ℝ)*(0:ℝ)+(((3/2000000):ℝ)*(0:ℝ)+((-69023/10000000):ℝ)*(0:ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((4779128443/100000000000000):ℝ)=(0:ℝ)*(0:ℝ)+(((-3867/10000000):ℝ)*((-3867/10000000):ℝ)+(((3/2000000):ℝ)*((3/2000000):ℝ)+((-69023/10000000):ℝ)*((-69023/10000000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((12877531573/50000000000000):ℝ)=((111/2000000):ℝ)*((111/2000000):ℝ)+(((-1659/5000000):ℝ)*((-1659/5000000):ℝ)+(((-154861/10000000):ℝ)*((-154861/10000000):ℝ)+((-20987/5000000):ℝ)*((-20987/5000000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((18368676797/25000000000000):ℝ)=(((111/2000000):ℝ)*(0:ℝ)+(((-1659/5000000):ℝ)*(0:ℝ)+(((-154861/10000000):ℝ)*((26577/1000000):ℝ)+((-20987/5000000):ℝ)*((-927893/5000000):ℝ))))+((0:ℝ)*((111/2000000):ℝ)+((0:ℝ)*((-1659/5000000):ℝ)+(((26577/1000000):ℝ)*((-154861/10000000):ℝ)+((-927893/5000000):ℝ)*((-20987/5000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((-222670868289/50000000000000):ℝ)=(((111/2000000):ℝ)*((3/1000000):ℝ)+(((-1659/5000000):ℝ)*((-1/25000):ℝ)+(((-154861/10000000):ℝ)*((53577/400000):ℝ)+((-20987/5000000):ℝ)*((363261/10000000):ℝ))))+(((3/1000000):ℝ)*((111/2000000):ℝ)+(((-1/25000):ℝ)*((-1659/5000000):ℝ)+(((53577/400000):ℝ)*((-154861/10000000):ℝ)+((363261/10000000):ℝ)*((-20987/5000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((-1966139707/25000000000000):ℝ)=(((111/2000000):ℝ)*((1961/10000000):ℝ)+(((-1659/5000000):ℝ)*((189/2000000):ℝ)+(((-154861/10000000):ℝ)*((23639/10000000):ℝ)+((-20987/5000000):ℝ)*((321/500000):ℝ))))+(((1961/10000000):ℝ)*((111/2000000):ℝ)+(((189/2000000):ℝ)*((-1659/5000000):ℝ)+(((23639/10000000):ℝ)*((-154861/10000000):ℝ)+((321/500000):ℝ)*((-20987/5000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((439321921337/12500000000000):ℝ)=(0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+(((26577/1000000):ℝ)*((26577/1000000):ℝ)+((-927893/5000000):ℝ)*((-927893/5000000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((-39769461987/6250000000000):ℝ)=((0:ℝ)*((3/1000000):ℝ)+((0:ℝ)*((-1/25000):ℝ)+(((26577/1000000):ℝ)*((53577/400000):ℝ)+((-927893/5000000):ℝ)*((363261/10000000):ℝ))))+(((3/1000000):ℝ)*(0:ℝ)+(((-1/25000):ℝ)*(0:ℝ)+(((53577/400000):ℝ)*((26577/1000000):ℝ)+((363261/10000000):ℝ)*((-927893/5000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((-563160909/5000000000000):ℝ)=((0:ℝ)*((1961/10000000):ℝ)+((0:ℝ)*((189/2000000):ℝ)+(((26577/1000000):ℝ)*((23639/10000000):ℝ)+((-927893/5000000):ℝ)*((321/500000):ℝ))))+(((1961/10000000):ℝ)*(0:ℝ)+(((189/2000000):ℝ)*(0:ℝ)+(((23639/10000000):ℝ)*((26577/1000000):ℝ)+((321/500000):ℝ)*((-927893/5000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((963009022823/50000000000000):ℝ)=((3/1000000):ℝ)*((3/1000000):ℝ)+(((-1/25000):ℝ)*((-1/25000):ℝ)+(((53577/400000):ℝ)*((53577/400000):ℝ)+((363261/10000000):ℝ)*((363261/10000000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((1359779361/2000000000000):ℝ)=(((3/1000000):ℝ)*((1961/10000000):ℝ)+(((-1/25000):ℝ)*((189/2000000):ℝ)+(((53577/400000):ℝ)*((23639/10000000):ℝ)+((363261/10000000):ℝ)*((321/500000):ℝ))))+(((1961/10000000):ℝ)*((3/1000000):ℝ)+(((189/2000000):ℝ)*((-1/25000):ℝ)+(((23639/10000000):ℝ)*((53577/400000):ℝ)+((321/500000):ℝ)*((363261/10000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((604757267/100000000000000):ℝ)=((1961/10000000):ℝ)*((1961/10000000):ℝ)+(((189/2000000):ℝ)*((189/2000000):ℝ)+(((23639/10000000):ℝ)*((23639/10000000):ℝ)+((321/500000):ℝ)*((321/500000):ℝ)))
    norm_num

set_option maxHeartbeats 4000000 in
theorem remainder_identity (i : Fin 4) (m : Fin 10) :
    profileCoefficients S7Explicit.canonicalQ i m+
      (∑ e,eta i e*flowCoefficients S7Explicit.canonicalQ e m)+
      matrixCoefficients (gramMatrix (remainderGram i)) m+
      matrixCoefficients (remainderPositive S7Explicit.canonicalQ i) m=0 := by
  rw [←gramCoefficients_eq]
  fin_cases i <;> fin_cases m
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e1951 S7Explicit.canonicalQ+((0:ℝ)*(e400 S7Explicit.canonicalQ)+((0:ℝ)*(e446 S7Explicit.canonicalQ)+(((77567711/5000000):ℝ)*(e446 S7Explicit.canonicalQ)+((3/2500000):ℝ)*(e481 S7Explicit.canonicalQ))))+((4627129/100000000000000):ℝ)+e1962 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e1952,e1953,e1954,e1955,e1956,e1957,e1958,e1959,e1961,e1962]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e1987 S7Explicit.canonicalQ+((0:ℝ)*(e1897 S7Explicit.canonicalQ)+((0:ℝ)*(e1919 S7Explicit.canonicalQ)+(((77567711/5000000):ℝ)*(e1926 S7Explicit.canonicalQ)+((3/2500000):ℝ)*(e1932 S7Explicit.canonicalQ))))+((-371939/3125000000000):ℝ)+(e1996 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e1953,e1955,e1988,e1989,e1990,e1991,e1992,e1993,e1995,e1996]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2019 S7Explicit.canonicalQ+((0:ℝ)*(e413 S7Explicit.canonicalQ)+((0:ℝ)*(e453 S7Explicit.canonicalQ)+(((77567711/5000000):ℝ)*(e472 S7Explicit.canonicalQ)+((3/2500000):ℝ)*(e486 S7Explicit.canonicalQ))))+(0:ℝ)+(e2025 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e1953,e1955,e2020,e2021,e2022,e2023,e2024,e2025]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2052 S7Explicit.canonicalQ+((0:ℝ)*(e421 S7Explicit.canonicalQ)+((0:ℝ)*(e456 S7Explicit.canonicalQ)+(((77567711/5000000):ℝ)*(e456 S7Explicit.canonicalQ)+((3/2500000):ℝ)*(e488 S7Explicit.canonicalQ))))+((-364853/10000000000000):ℝ)+(e2061 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e1953,e1955,e2053,e2054,e2055,e2056,e2057,e2058,e2060,e2061]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2072 S7Explicit.canonicalQ+((0:ℝ)*(e1901 S7Explicit.canonicalQ)+((0:ℝ)*(e1920 S7Explicit.canonicalQ)+(((77567711/5000000):ℝ)*(e1927 S7Explicit.canonicalQ)+((3/2500000):ℝ)*(e1933 S7Explicit.canonicalQ))))+((138338619721/100000000000000):ℝ)+e2081 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e1953,e1955,e2073,e2074,e2075,e2076,e2077,e2078,e2080,e2081]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2106 S7Explicit.canonicalQ+((0:ℝ)*(e1909 S7Explicit.canonicalQ)+((0:ℝ)*(e1922 S7Explicit.canonicalQ)+(((77567711/5000000):ℝ)*(e1928 S7Explicit.canonicalQ)+((3/2500000):ℝ)*(e1936 S7Explicit.canonicalQ))))+(0:ℝ)+(e2112 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e1953,e1955,e2107,e2108,e2109,e2110,e2111,e2112]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2137 S7Explicit.canonicalQ+((0:ℝ)*(e1917 S7Explicit.canonicalQ)+((0:ℝ)*(e1924 S7Explicit.canonicalQ)+(((77567711/5000000):ℝ)*(e1929 S7Explicit.canonicalQ)+((3/2500000):ℝ)*(e1938 S7Explicit.canonicalQ))))+((27151547/50000000000000):ℝ)+(e2146 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e1953,e1955,e2138,e2139,e2140,e2141,e2142,e2143,e2145,e2146]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2155 S7Explicit.canonicalQ+((0:ℝ)*(e432 S7Explicit.canonicalQ)+((0:ℝ)*(e432 S7Explicit.canonicalQ)+(((77567711/5000000):ℝ)*(e477 S7Explicit.canonicalQ)+((3/2500000):ℝ)*(e492 S7Explicit.canonicalQ))))+(0:ℝ)+e2 S7Explicit.canonicalQ=0
    have hz := RootCriticalZeros.zero_2161
    dsimp only [e1,e2,e1953,e1955,e2156,e2157,e2158,e2159,e2160,e2161] at hz
    dsimp only [e2]
    linarith only [hz]
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2184 S7Explicit.canonicalQ+((0:ℝ)*(e440 S7Explicit.canonicalQ)+((0:ℝ)*(e440 S7Explicit.canonicalQ)+(((77567711/5000000):ℝ)*(e480 S7Explicit.canonicalQ)+((3/2500000):ℝ)*(e495 S7Explicit.canonicalQ))))+(0:ℝ)+(e2190 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e1953,e1955,e2185,e2186,e2187,e2188,e2189,e2190]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2203 S7Explicit.canonicalQ+((0:ℝ)*(e444 S7Explicit.canonicalQ)+((0:ℝ)*(e444 S7Explicit.canonicalQ)+(((77567711/5000000):ℝ)*(e444 S7Explicit.canonicalQ)+((3/2500000):ℝ)*(e444 S7Explicit.canonicalQ))))+((1473037/50000000000000):ℝ)+e2212 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e1953,e1955,e2204,e2205,e2206,e2207,e2208,e2209,e2211,e2212]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2225 S7Explicit.canonicalQ+((0:ℝ)*(e400 S7Explicit.canonicalQ)+((0:ℝ)*(e446 S7Explicit.canonicalQ)+(((1338341/1250000):ℝ)*(e446 S7Explicit.canonicalQ)+((11/5000000):ℝ)*(e481 S7Explicit.canonicalQ))))+((784328359/50000000000000):ℝ)+e2236 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e2226,e2227,e2228,e2229,e2230,e2231,e2232,e2233,e2235,e2236]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2260 S7Explicit.canonicalQ+((0:ℝ)*(e1897 S7Explicit.canonicalQ)+((0:ℝ)*(e1919 S7Explicit.canonicalQ)+(((1338341/1250000):ℝ)*(e1926 S7Explicit.canonicalQ)+((11/5000000):ℝ)*(e1932 S7Explicit.canonicalQ))))+((493833217/50000000000000):ℝ)+(e2269 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e2227,e2229,e2261,e2262,e2263,e2264,e2265,e2266,e2268,e2269]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2282 S7Explicit.canonicalQ+((0:ℝ)*(e413 S7Explicit.canonicalQ)+((0:ℝ)*(e453 S7Explicit.canonicalQ)+(((1338341/1250000):ℝ)*(e472 S7Explicit.canonicalQ)+((11/5000000):ℝ)*(e486 S7Explicit.canonicalQ))))+(0:ℝ)+(e2288 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e2227,e2229,e2283,e2284,e2285,e2286,e2287,e2288]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2314 S7Explicit.canonicalQ+((0:ℝ)*(e421 S7Explicit.canonicalQ)+((0:ℝ)*(e456 S7Explicit.canonicalQ)+(((1338341/1250000):ℝ)*(e456 S7Explicit.canonicalQ)+((11/5000000):ℝ)*(e488 S7Explicit.canonicalQ))))+((-2424683551/10000000000000):ℝ)+(e2323 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e2227,e2229,e2315,e2316,e2317,e2318,e2319,e2320,e2322,e2323]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2333 S7Explicit.canonicalQ+((0:ℝ)*(e1901 S7Explicit.canonicalQ)+((0:ℝ)*(e1920 S7Explicit.canonicalQ)+(((1338341/1250000):ℝ)*(e1927 S7Explicit.canonicalQ)+((11/5000000):ℝ)*(e1933 S7Explicit.canonicalQ))))+((158968241/100000000000000):ℝ)+e2342 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e2227,e2229,e2334,e2335,e2336,e2337,e2338,e2339,e2341,e2342]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2364 S7Explicit.canonicalQ+((0:ℝ)*(e1909 S7Explicit.canonicalQ)+((0:ℝ)*(e1922 S7Explicit.canonicalQ)+(((1338341/1250000):ℝ)*(e1928 S7Explicit.canonicalQ)+((11/5000000):ℝ)*(e1936 S7Explicit.canonicalQ))))+(0:ℝ)+(e2370 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e2227,e2229,e2365,e2366,e2367,e2368,e2369,e2370]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2393 S7Explicit.canonicalQ+((0:ℝ)*(e1917 S7Explicit.canonicalQ)+((0:ℝ)*(e1924 S7Explicit.canonicalQ)+(((1338341/1250000):ℝ)*(e1929 S7Explicit.canonicalQ)+((11/5000000):ℝ)*(e1938 S7Explicit.canonicalQ))))+((-1921024903/25000000000000):ℝ)+(e2402 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e2227,e2229,e2394,e2395,e2396,e2397,e2398,e2399,e2401,e2402]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e991 S7Explicit.canonicalQ+((0:ℝ)*(e432 S7Explicit.canonicalQ)+((0:ℝ)*(e432 S7Explicit.canonicalQ)+(((1338341/1250000):ℝ)*(e477 S7Explicit.canonicalQ)+((11/5000000):ℝ)*(e492 S7Explicit.canonicalQ))))+(0:ℝ)+e2 S7Explicit.canonicalQ=0
    have hz := RootCriticalZeros.zero_2407
    dsimp only [e1,e2,e992,e2227,e2229,e2403,e2404,e2405,e2406,e2407] at hz
    dsimp only [e2]
    linarith only [hz]
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2420 S7Explicit.canonicalQ+((0:ℝ)*(e440 S7Explicit.canonicalQ)+((0:ℝ)*(e440 S7Explicit.canonicalQ)+(((1338341/1250000):ℝ)*(e480 S7Explicit.canonicalQ)+((11/5000000):ℝ)*(e495 S7Explicit.canonicalQ))))+(0:ℝ)+(e2426 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e2227,e2229,e2421,e2422,e2423,e2424,e2425,e2426]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2438 S7Explicit.canonicalQ+((0:ℝ)*(e444 S7Explicit.canonicalQ)+((0:ℝ)*(e444 S7Explicit.canonicalQ)+(((1338341/1250000):ℝ)*(e444 S7Explicit.canonicalQ)+((11/5000000):ℝ)*(e444 S7Explicit.canonicalQ))))+((94326551253/100000000000000):ℝ)+e2447 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e2227,e2229,e2439,e2440,e2441,e2442,e2443,e2444,e2446,e2447]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2459 S7Explicit.canonicalQ+((0:ℝ)*(e400 S7Explicit.canonicalQ)+((0:ℝ)*(e446 S7Explicit.canonicalQ)+(((239/10000000):ℝ)*(e446 S7Explicit.canonicalQ)+((167/10000000):ℝ)*(e481 S7Explicit.canonicalQ))))+((6199209931549/50000000000000):ℝ)+e2470 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e2460,e2461,e2462,e2463,e2464,e2465,e2466,e2467,e2469,e2470]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2489 S7Explicit.canonicalQ+((0:ℝ)*(e1897 S7Explicit.canonicalQ)+((0:ℝ)*(e1919 S7Explicit.canonicalQ)+(((239/10000000):ℝ)*(e1926 S7Explicit.canonicalQ)+((167/10000000):ℝ)*(e1932 S7Explicit.canonicalQ))))+((-1323933123/50000000000000):ℝ)+(e2498 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e2461,e2463,e2490,e2491,e2492,e2493,e2494,e2495,e2497,e2498]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2520 S7Explicit.canonicalQ+((0:ℝ)*(e413 S7Explicit.canonicalQ)+((0:ℝ)*(e453 S7Explicit.canonicalQ)+(((239/10000000):ℝ)*(e472 S7Explicit.canonicalQ)+((167/10000000):ℝ)*(e486 S7Explicit.canonicalQ))))+(0:ℝ)+(e2526 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e2461,e2463,e2521,e2522,e2523,e2524,e2525,e2526]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2551 S7Explicit.canonicalQ+((0:ℝ)*(e421 S7Explicit.canonicalQ)+((0:ℝ)*(e456 S7Explicit.canonicalQ)+(((239/10000000):ℝ)*(e456 S7Explicit.canonicalQ)+((167/10000000):ℝ)*(e488 S7Explicit.canonicalQ))))+((-6075982083/1250000000000):ℝ)+(e2560 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e2461,e2463,e2552,e2553,e2554,e2555,e2556,e2557,e2559,e2560]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2566 S7Explicit.canonicalQ+((0:ℝ)*(e1901 S7Explicit.canonicalQ)+((0:ℝ)*(e1920 S7Explicit.canonicalQ)+(((239/10000000):ℝ)*(e1927 S7Explicit.canonicalQ)+((167/10000000):ℝ)*(e1933 S7Explicit.canonicalQ))))+((220277961/100000000000000):ℝ)+e2575 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e2461,e2463,e2567,e2568,e2569,e2570,e2571,e2572,e2574,e2575]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2594 S7Explicit.canonicalQ+((0:ℝ)*(e1909 S7Explicit.canonicalQ)+((0:ℝ)*(e1922 S7Explicit.canonicalQ)+(((239/10000000):ℝ)*(e1928 S7Explicit.canonicalQ)+((167/10000000):ℝ)*(e1936 S7Explicit.canonicalQ))))+(0:ℝ)+(e2600 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e2461,e2463,e2595,e2596,e2597,e2598,e2599,e2600]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2619 S7Explicit.canonicalQ+((0:ℝ)*(e1917 S7Explicit.canonicalQ)+((0:ℝ)*(e1924 S7Explicit.canonicalQ)+(((239/10000000):ℝ)*(e1929 S7Explicit.canonicalQ)+((167/10000000):ℝ)*(e1938 S7Explicit.canonicalQ))))+((25745561/50000000000000):ℝ)+(e2628 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e2461,e2463,e2620,e2621,e2622,e2623,e2624,e2625,e2627,e2628]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2637 S7Explicit.canonicalQ+((0:ℝ)*(e432 S7Explicit.canonicalQ)+((0:ℝ)*(e432 S7Explicit.canonicalQ)+(((239/10000000):ℝ)*(e477 S7Explicit.canonicalQ)+((167/10000000):ℝ)*(e492 S7Explicit.canonicalQ))))+(0:ℝ)+e2 S7Explicit.canonicalQ=0
    have hz := RootCriticalZeros.zero_2643
    dsimp only [e1,e2,e2461,e2463,e2638,e2639,e2640,e2641,e2642,e2643] at hz
    dsimp only [e2]
    linarith only [hz]
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2665 S7Explicit.canonicalQ+((0:ℝ)*(e440 S7Explicit.canonicalQ)+((0:ℝ)*(e440 S7Explicit.canonicalQ)+(((239/10000000):ℝ)*(e480 S7Explicit.canonicalQ)+((167/10000000):ℝ)*(e495 S7Explicit.canonicalQ))))+(0:ℝ)+(e2671 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e2461,e2463,e2666,e2667,e2668,e2669,e2670,e2671]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2683 S7Explicit.canonicalQ+((0:ℝ)*(e444 S7Explicit.canonicalQ)+((0:ℝ)*(e444 S7Explicit.canonicalQ)+(((239/10000000):ℝ)*(e444 S7Explicit.canonicalQ)+((167/10000000):ℝ)*(e444 S7Explicit.canonicalQ))))+((4779128443/100000000000000):ℝ)+e2692 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e2461,e2463,e2684,e2685,e2686,e2687,e2688,e2689,e2691,e2692]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2704 S7Explicit.canonicalQ+(((1/312500):ℝ)*(e400 S7Explicit.canonicalQ)+(((111/10000000):ℝ)*(e446 S7Explicit.canonicalQ)+(((13/1000000):ℝ)*(e446 S7Explicit.canonicalQ)+((33/10000000):ℝ)*(e481 S7Explicit.canonicalQ))))+((12877531573/50000000000000):ℝ)+e2721 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e2705,e2706,e2707,e2708,e2709,e2710,e2711,e2712,e2713,e2714,e2715,e2716,e2717,e2718,e2720,e2721]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2740 S7Explicit.canonicalQ+(((1/312500):ℝ)*(e1897 S7Explicit.canonicalQ)+(((111/10000000):ℝ)*(e1919 S7Explicit.canonicalQ)+(((13/1000000):ℝ)*(e1926 S7Explicit.canonicalQ)+((33/10000000):ℝ)*(e1932 S7Explicit.canonicalQ))))+((18368676797/25000000000000):ℝ)+(e2753 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e2706,e2708,e2711,e2714,e2741,e2742,e2743,e2744,e2745,e2746,e2747,e2748,e2749,e2750,e2752,e2753]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2779 S7Explicit.canonicalQ+(((1/312500):ℝ)*(e413 S7Explicit.canonicalQ)+(((111/10000000):ℝ)*(e453 S7Explicit.canonicalQ)+(((13/1000000):ℝ)*(e472 S7Explicit.canonicalQ)+((33/10000000):ℝ)*(e486 S7Explicit.canonicalQ))))+((-222670868289/50000000000000):ℝ)+(e2792 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e2706,e2708,e2711,e2714,e2780,e2781,e2782,e2783,e2784,e2785,e2786,e2787,e2788,e2789,e2791,e2792]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2817 S7Explicit.canonicalQ+(((1/312500):ℝ)*(e421 S7Explicit.canonicalQ)+(((111/10000000):ℝ)*(e456 S7Explicit.canonicalQ)+(((13/1000000):ℝ)*(e456 S7Explicit.canonicalQ)+((33/10000000):ℝ)*(e488 S7Explicit.canonicalQ))))+((-1966139707/25000000000000):ℝ)+(e2830 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e2706,e2708,e2711,e2714,e2818,e2819,e2820,e2821,e2822,e2823,e2824,e2825,e2826,e2827,e2829,e2830]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2836 S7Explicit.canonicalQ+(((1/312500):ℝ)*(e1901 S7Explicit.canonicalQ)+(((111/10000000):ℝ)*(e1920 S7Explicit.canonicalQ)+(((13/1000000):ℝ)*(e1927 S7Explicit.canonicalQ)+((33/10000000):ℝ)*(e1933 S7Explicit.canonicalQ))))+((439321921337/12500000000000):ℝ)+e2849 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e2706,e2708,e2711,e2714,e2837,e2838,e2839,e2840,e2841,e2842,e2843,e2844,e2845,e2846,e2848,e2849]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2869 S7Explicit.canonicalQ+(((1/312500):ℝ)*(e1909 S7Explicit.canonicalQ)+(((111/10000000):ℝ)*(e1922 S7Explicit.canonicalQ)+(((13/1000000):ℝ)*(e1928 S7Explicit.canonicalQ)+((33/10000000):ℝ)*(e1936 S7Explicit.canonicalQ))))+((-39769461987/6250000000000):ℝ)+(e2882 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e2706,e2708,e2711,e2714,e2870,e2871,e2872,e2873,e2874,e2875,e2876,e2877,e2878,e2879,e2881,e2882]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2901 S7Explicit.canonicalQ+(((1/312500):ℝ)*(e1917 S7Explicit.canonicalQ)+(((111/10000000):ℝ)*(e1924 S7Explicit.canonicalQ)+(((13/1000000):ℝ)*(e1929 S7Explicit.canonicalQ)+((33/10000000):ℝ)*(e1938 S7Explicit.canonicalQ))))+((-563160909/5000000000000):ℝ)+(e2914 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e2706,e2708,e2711,e2714,e2902,e2903,e2904,e2905,e2906,e2907,e2908,e2909,e2910,e2911,e2913,e2914]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2926 S7Explicit.canonicalQ+(((1/312500):ℝ)*(e432 S7Explicit.canonicalQ)+(((111/10000000):ℝ)*(e432 S7Explicit.canonicalQ)+(((13/1000000):ℝ)*(e477 S7Explicit.canonicalQ)+((33/10000000):ℝ)*(e492 S7Explicit.canonicalQ))))+((963009022823/50000000000000):ℝ)+e2939 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e2706,e2708,e2711,e2714,e2927,e2928,e2929,e2930,e2931,e2932,e2933,e2934,e2935,e2936,e2938,e2939]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2965 S7Explicit.canonicalQ+(((1/312500):ℝ)*(e440 S7Explicit.canonicalQ)+(((111/10000000):ℝ)*(e440 S7Explicit.canonicalQ)+(((13/1000000):ℝ)*(e480 S7Explicit.canonicalQ)+((33/10000000):ℝ)*(e495 S7Explicit.canonicalQ))))+((1359779361/2000000000000):ℝ)+(e2978 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e2706,e2708,e2711,e2714,e2966,e2967,e2968,e2969,e2970,e2971,e2972,e2973,e2974,e2975,e2977,e2978]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e2990 S7Explicit.canonicalQ+(((1/312500):ℝ)*(e444 S7Explicit.canonicalQ)+(((111/10000000):ℝ)*(e444 S7Explicit.canonicalQ)+(((13/1000000):ℝ)*(e444 S7Explicit.canonicalQ)+((33/10000000):ℝ)*(e444 S7Explicit.canonicalQ))))+((604757267/100000000000000):ℝ)+e3003 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e2706,e2708,e2711,e2714,e2991,e2992,e2993,e2994,e2995,e2996,e2997,e2998,e2999,e3000,e3002,e3003]
    ring

end KuramotoCore.QuarterKernel.RootMass1
#print axioms KuramotoCore.QuarterKernel.RootMass1.gramCoefficients_eq
#print axioms KuramotoCore.QuarterKernel.RootMass1.remainder_identity
