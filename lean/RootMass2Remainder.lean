import RootMass2Coefficients
import RootCriticalZeros2

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootMass2
open RootAlgebraicIntervals

noncomputable def gramCoefficients : Fin 4→Fin 10→ℝ := ![![(70373/25000000000000),(4759/625000000000),0,(-8442223/12500000000000),(1257954697/6250000000000),0,(-1972542331/12500000000000),0,0,(421591703201/100000000000000)],![(3785201/100000000000000),(8497/12500000000),0,(-311419/10000000000000),(80239060229/100000000000000),0,(-59200441/50000000000000),0,0,(160469/10000000000000)],![(11828271078147/100000000000000),(-525445291519/50000000000000),(-1310502577823/50000000000000),(-794633205503/50000000000000),(265825701929/100000000000000),(12268756267/12500000000000),(1766473381/2500000000000),(1005523598381/100000000000000),(8810212357/5000000000000),(53387968641/100000000000000)],![(520651/12500000000000),(-50202183/5000000000000),0,(-33557/1000000000000),(99689853169/4000000000000),0,(12313743/5000000000000),0,0,(1730029/100000000000000)]]

set_option maxHeartbeats 4000000 in
theorem gramCoefficients_eq (i : Fin 4) (m : Fin 10) :
    gramCoefficients i m=matrixCoefficients (gramMatrix (remainderGram i)) m := by
  fin_cases i <;> fin_cases m
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((70373/25000000000000):ℝ)=(0:ℝ)*(0:ℝ)+(((33/625000):ℝ)*((33/625000):ℝ)+(((-1/5000000):ℝ)*((-1/5000000):ℝ)+((-13/2500000):ℝ)*((-13/2500000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((4759/625000000000):ℝ)=((0:ℝ)*(0:ℝ)+(((33/625000):ℝ)*(0:ℝ)+(((-1/5000000):ℝ)*((8831/625000):ℝ)+((-13/2500000):ℝ)*((-3189/2500000):ℝ))))+((0:ℝ)*(0:ℝ)+((0:ℝ)*((33/625000):ℝ)+(((8831/625000):ℝ)*((-1/5000000):ℝ)+((-3189/2500000):ℝ)*((-13/2500000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=((0:ℝ)*(0:ℝ)+(((33/625000):ℝ)*(0:ℝ)+(((-1/5000000):ℝ)*(0:ℝ)+((-13/2500000):ℝ)*(0:ℝ))))+((0:ℝ)*(0:ℝ)+((0:ℝ)*((33/625000):ℝ)+((0:ℝ)*((-1/5000000):ℝ)+(0:ℝ)*((-13/2500000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((-8442223/12500000000000):ℝ)=((0:ℝ)*(0:ℝ)+(((33/625000):ℝ)*(0:ℝ)+(((-1/5000000):ℝ)*((347/1250000):ℝ)+((-13/2500000):ℝ)*((129859/2000000):ℝ))))+((0:ℝ)*(0:ℝ)+((0:ℝ)*((33/625000):ℝ)+(((347/1250000):ℝ)*((-1/5000000):ℝ)+((129859/2000000):ℝ)*((-13/2500000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((1257954697/6250000000000):ℝ)=(0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+(((8831/625000):ℝ)*((8831/625000):ℝ)+((-3189/2500000):ℝ)*((-3189/2500000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+(((8831/625000):ℝ)*(0:ℝ)+((-3189/2500000):ℝ)*(0:ℝ))))+((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+((0:ℝ)*((8831/625000):ℝ)+(0:ℝ)*((-3189/2500000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((-1972542331/12500000000000):ℝ)=((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+(((8831/625000):ℝ)*((347/1250000):ℝ)+((-3189/2500000):ℝ)*((129859/2000000):ℝ))))+((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+(((347/1250000):ℝ)*((8831/625000):ℝ)+((129859/2000000):ℝ)*((-3189/2500000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=(0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+(0:ℝ)*(0:ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+((0:ℝ)*((347/1250000):ℝ)+(0:ℝ)*((129859/2000000):ℝ))))+((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+(((347/1250000):ℝ)*(0:ℝ)+((129859/2000000):ℝ)*(0:ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((421591703201/100000000000000):ℝ)=(0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+(((347/1250000):ℝ)*((347/1250000):ℝ)+((129859/2000000):ℝ)*((129859/2000000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((3785201/100000000000000):ℝ)=(0:ℝ)*(0:ℝ)+(((401/10000000):ℝ)*((401/10000000):ℝ)+(((-19/100000):ℝ)*((-19/100000):ℝ)+((-3/250000):ℝ)*((-3/250000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((8497/12500000000):ℝ)=((0:ℝ)*(0:ℝ)+(((401/10000000):ℝ)*(0:ℝ)+(((-19/100000):ℝ)*((1/5000000):ℝ)+((-3/250000):ℝ)*((-56653/2000000):ℝ))))+((0:ℝ)*(0:ℝ)+((0:ℝ)*((401/10000000):ℝ)+(((1/5000000):ℝ)*((-19/100000):ℝ)+((-56653/2000000):ℝ)*((-3/250000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=((0:ℝ)*(0:ℝ)+(((401/10000000):ℝ)*(0:ℝ)+(((-19/100000):ℝ)*(0:ℝ)+((-3/250000):ℝ)*(0:ℝ))))+((0:ℝ)*(0:ℝ)+((0:ℝ)*((401/10000000):ℝ)+((0:ℝ)*((-19/100000):ℝ)+(0:ℝ)*((-3/250000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((-311419/10000000000000):ℝ)=((0:ℝ)*(0:ℝ)+(((401/10000000):ℝ)*((157/2000000):ℝ)+(((-19/100000):ℝ)*((243/2500000):ℝ)+((-3/250000):ℝ)*((209/10000000):ℝ))))+((0:ℝ)*(0:ℝ)+(((157/2000000):ℝ)*((401/10000000):ℝ)+(((243/2500000):ℝ)*((-19/100000):ℝ)+((209/10000000):ℝ)*((-3/250000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((80239060229/100000000000000):ℝ)=(0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+(((1/5000000):ℝ)*((1/5000000):ℝ)+((-56653/2000000):ℝ)*((-56653/2000000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+(((1/5000000):ℝ)*(0:ℝ)+((-56653/2000000):ℝ)*(0:ℝ))))+((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+((0:ℝ)*((1/5000000):ℝ)+(0:ℝ)*((-56653/2000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((-59200441/50000000000000):ℝ)=((0:ℝ)*(0:ℝ)+((0:ℝ)*((157/2000000):ℝ)+(((1/5000000):ℝ)*((243/2500000):ℝ)+((-56653/2000000):ℝ)*((209/10000000):ℝ))))+((0:ℝ)*(0:ℝ)+(((157/2000000):ℝ)*(0:ℝ)+(((243/2500000):ℝ)*((1/5000000):ℝ)+((209/10000000):ℝ)*((-56653/2000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=(0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+(0:ℝ)*(0:ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=((0:ℝ)*(0:ℝ)+((0:ℝ)*((157/2000000):ℝ)+((0:ℝ)*((243/2500000):ℝ)+(0:ℝ)*((209/10000000):ℝ))))+((0:ℝ)*(0:ℝ)+(((157/2000000):ℝ)*(0:ℝ)+(((243/2500000):ℝ)*(0:ℝ)+((209/10000000):ℝ)*(0:ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((160469/10000000000000):ℝ)=(0:ℝ)*(0:ℝ)+(((157/2000000):ℝ)*((157/2000000):ℝ)+(((243/2500000):ℝ)*((243/2500000):ℝ)+((209/10000000):ℝ)*((209/10000000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((11828271078147/100000000000000):ℝ)=((131/10000000):ℝ)*((131/10000000):ℝ)+(((-4621/2000000):ℝ)*((-4621/2000000):ℝ)+(((107731/10000000):ℝ)*((107731/10000000):ℝ)+((-171873/500000):ℝ)*((-171873/500000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((-525445291519/50000000000000):ℝ)=(((131/10000000):ℝ)*(0:ℝ)+(((-4621/2000000):ℝ)*((-245571/5000000):ℝ)+(((107731/10000000):ℝ)*((-20479/10000000):ℝ)+((-171873/500000):ℝ)*((77759/5000000):ℝ))))+((0:ℝ)*((131/10000000):ℝ)+(((-245571/5000000):ℝ)*((-4621/2000000):ℝ)+(((-20479/10000000):ℝ)*((107731/10000000):ℝ)+((77759/5000000):ℝ)*((-171873/500000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((-1310502577823/50000000000000):ℝ)=(((131/10000000):ℝ)*(0:ℝ)+(((-4621/2000000):ℝ)*((-8259/10000000):ℝ)+(((107731/10000000):ℝ)*((457541/5000000):ℝ)+((-171873/500000):ℝ)*((51247/1250000):ℝ))))+((0:ℝ)*((131/10000000):ℝ)+(((-8259/10000000):ℝ)*((-4621/2000000):ℝ)+(((457541/5000000):ℝ)*((107731/10000000):ℝ)+((51247/1250000):ℝ)*((-171873/500000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((-794633205503/50000000000000):ℝ)=(((131/10000000):ℝ)*((1949/10000000):ℝ)+(((-4621/2000000):ℝ)*((149/1000000):ℝ)+(((107731/10000000):ℝ)*((-1793/2500000):ℝ)+((-171873/500000):ℝ)*((115467/5000000):ℝ))))+(((1949/10000000):ℝ)*((131/10000000):ℝ)+(((149/1000000):ℝ)*((-4621/2000000):ℝ)+(((-1793/2500000):ℝ)*((107731/10000000):ℝ)+((115467/5000000):ℝ)*((-171873/500000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((265825701929/100000000000000):ℝ)=(0:ℝ)*(0:ℝ)+(((-245571/5000000):ℝ)*((-245571/5000000):ℝ)+(((-20479/10000000):ℝ)*((-20479/10000000):ℝ)+((77759/5000000):ℝ)*((77759/5000000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((12268756267/12500000000000):ℝ)=((0:ℝ)*(0:ℝ)+(((-245571/5000000):ℝ)*((-8259/10000000):ℝ)+(((-20479/10000000):ℝ)*((457541/5000000):ℝ)+((77759/5000000):ℝ)*((51247/1250000):ℝ))))+((0:ℝ)*(0:ℝ)+(((-8259/10000000):ℝ)*((-245571/5000000):ℝ)+(((457541/5000000):ℝ)*((-20479/10000000):ℝ)+((51247/1250000):ℝ)*((77759/5000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((1766473381/2500000000000):ℝ)=((0:ℝ)*((1949/10000000):ℝ)+(((-245571/5000000):ℝ)*((149/1000000):ℝ)+(((-20479/10000000):ℝ)*((-1793/2500000):ℝ)+((77759/5000000):ℝ)*((115467/5000000):ℝ))))+(((1949/10000000):ℝ)*(0:ℝ)+(((149/1000000):ℝ)*((-245571/5000000):ℝ)+(((-1793/2500000):ℝ)*((-20479/10000000):ℝ)+((115467/5000000):ℝ)*((77759/5000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((1005523598381/100000000000000):ℝ)=(0:ℝ)*(0:ℝ)+(((-8259/10000000):ℝ)*((-8259/10000000):ℝ)+(((457541/5000000):ℝ)*((457541/5000000):ℝ)+((51247/1250000):ℝ)*((51247/1250000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((8810212357/5000000000000):ℝ)=((0:ℝ)*((1949/10000000):ℝ)+(((-8259/10000000):ℝ)*((149/1000000):ℝ)+(((457541/5000000):ℝ)*((-1793/2500000):ℝ)+((51247/1250000):ℝ)*((115467/5000000):ℝ))))+(((1949/10000000):ℝ)*(0:ℝ)+(((149/1000000):ℝ)*((-8259/10000000):ℝ)+(((-1793/2500000):ℝ)*((457541/5000000):ℝ)+((115467/5000000):ℝ)*((51247/1250000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((53387968641/100000000000000):ℝ)=((1949/10000000):ℝ)*((1949/10000000):ℝ)+(((149/1000000):ℝ)*((149/1000000):ℝ)+(((-1793/2500000):ℝ)*((-1793/2500000):ℝ)+((115467/5000000):ℝ)*((115467/5000000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((520651/12500000000000):ℝ)=(0:ℝ)*(0:ℝ)+(((107/2500000):ℝ)*((107/2500000):ℝ)+(((-197/1000000):ℝ)*((-197/1000000):ℝ)+((159/5000000):ℝ)*((159/5000000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((-50202183/5000000000000):ℝ)=((0:ℝ)*(0:ℝ)+(((107/2500000):ℝ)*(0:ℝ)+(((-197/1000000):ℝ)*(0:ℝ)+((159/5000000):ℝ)*((-315737/2000000):ℝ))))+((0:ℝ)*(0:ℝ)+((0:ℝ)*((107/2500000):ℝ)+((0:ℝ)*((-197/1000000):ℝ)+((-315737/2000000):ℝ)*((159/5000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=((0:ℝ)*(0:ℝ)+(((107/2500000):ℝ)*(0:ℝ)+(((-197/1000000):ℝ)*(0:ℝ)+((159/5000000):ℝ)*(0:ℝ))))+((0:ℝ)*(0:ℝ)+((0:ℝ)*((107/2500000):ℝ)+((0:ℝ)*((-197/1000000):ℝ)+(0:ℝ)*((159/5000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((-33557/1000000000000):ℝ)=((0:ℝ)*(0:ℝ)+(((107/2500000):ℝ)*((207/2500000):ℝ)+(((-197/1000000):ℝ)*((1019/10000000):ℝ)+((159/5000000):ℝ)*((-39/5000000):ℝ))))+((0:ℝ)*(0:ℝ)+(((207/2500000):ℝ)*((107/2500000):ℝ)+(((1019/10000000):ℝ)*((-197/1000000):ℝ)+((-39/5000000):ℝ)*((159/5000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((99689853169/4000000000000):ℝ)=(0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+((-315737/2000000):ℝ)*((-315737/2000000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+((-315737/2000000):ℝ)*(0:ℝ))))+((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+(0:ℝ)*((-315737/2000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((12313743/5000000000000):ℝ)=((0:ℝ)*(0:ℝ)+((0:ℝ)*((207/2500000):ℝ)+((0:ℝ)*((1019/10000000):ℝ)+((-315737/2000000):ℝ)*((-39/5000000):ℝ))))+((0:ℝ)*(0:ℝ)+(((207/2500000):ℝ)*(0:ℝ)+(((1019/10000000):ℝ)*(0:ℝ)+((-39/5000000):ℝ)*((-315737/2000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=(0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+(0:ℝ)*(0:ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=((0:ℝ)*(0:ℝ)+((0:ℝ)*((207/2500000):ℝ)+((0:ℝ)*((1019/10000000):ℝ)+(0:ℝ)*((-39/5000000):ℝ))))+((0:ℝ)*(0:ℝ)+(((207/2500000):ℝ)*(0:ℝ)+(((1019/10000000):ℝ)*(0:ℝ)+((-39/5000000):ℝ)*(0:ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((1730029/100000000000000):ℝ)=(0:ℝ)*(0:ℝ)+(((207/2500000):ℝ)*((207/2500000):ℝ)+(((1019/10000000):ℝ)*((1019/10000000):ℝ)+((-39/5000000):ℝ)*((-39/5000000):ℝ)))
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
    change e3303 S7Explicit.canonicalQ+((0:ℝ)*(e400 S7Explicit.canonicalQ)+(((213327/10000000):ℝ)*(e446 S7Explicit.canonicalQ)+(((154498521/10000000):ℝ)*(e446 S7Explicit.canonicalQ)+(0:ℝ)*(e481 S7Explicit.canonicalQ))))+((70373/25000000000000):ℝ)+e3314 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e3304,e3305,e3306,e3307,e3308,e3309,e3310,e3311,e3313,e3314]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e3339 S7Explicit.canonicalQ+((0:ℝ)*(e1897 S7Explicit.canonicalQ)+(((213327/10000000):ℝ)*(e1919 S7Explicit.canonicalQ)+(((154498521/10000000):ℝ)*(e1926 S7Explicit.canonicalQ)+(0:ℝ)*(e1932 S7Explicit.canonicalQ))))+((4759/625000000000):ℝ)+(e3348 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e3305,e3307,e3340,e3341,e3342,e3343,e3344,e3345,e3347,e3348]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e3373 S7Explicit.canonicalQ+((0:ℝ)*(e413 S7Explicit.canonicalQ)+(((213327/10000000):ℝ)*(e472 S7Explicit.canonicalQ)+(((154498521/10000000):ℝ)*(e3285 S7Explicit.canonicalQ)+(0:ℝ)*(e3288 S7Explicit.canonicalQ))))+(0:ℝ)+(e3379 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e3305,e3307,e3374,e3375,e3376,e3377,e3378,e3379]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e3406 S7Explicit.canonicalQ+((0:ℝ)*(e421 S7Explicit.canonicalQ)+(((213327/10000000):ℝ)*(e456 S7Explicit.canonicalQ)+(((154498521/10000000):ℝ)*(e456 S7Explicit.canonicalQ)+(0:ℝ)*(e488 S7Explicit.canonicalQ))))+((-8442223/12500000000000):ℝ)+(e3415 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e3305,e3307,e3407,e3408,e3409,e3410,e3411,e3412,e3414,e3415]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e3426 S7Explicit.canonicalQ+((0:ℝ)*(e1901 S7Explicit.canonicalQ)+(((213327/10000000):ℝ)*(e1920 S7Explicit.canonicalQ)+(((154498521/10000000):ℝ)*(e1927 S7Explicit.canonicalQ)+(0:ℝ)*(e1933 S7Explicit.canonicalQ))))+((1257954697/6250000000000):ℝ)+e3435 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e3305,e3307,e3427,e3428,e3429,e3430,e3431,e3432,e3434,e3435]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e3459 S7Explicit.canonicalQ+((0:ℝ)*(e1909 S7Explicit.canonicalQ)+(((213327/10000000):ℝ)*(e3282 S7Explicit.canonicalQ)+(((154498521/10000000):ℝ)*(e3286 S7Explicit.canonicalQ)+(0:ℝ)*(e3290 S7Explicit.canonicalQ))))+(0:ℝ)+(e3465 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e3305,e3307,e3460,e3461,e3462,e3463,e3464,e3465]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e3490 S7Explicit.canonicalQ+((0:ℝ)*(e1917 S7Explicit.canonicalQ)+(((213327/10000000):ℝ)*(e1924 S7Explicit.canonicalQ)+(((154498521/10000000):ℝ)*(e1929 S7Explicit.canonicalQ)+(0:ℝ)*(e1938 S7Explicit.canonicalQ))))+((-1972542331/12500000000000):ℝ)+(e3499 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e3305,e3307,e3491,e3492,e3493,e3494,e3495,e3496,e3498,e3499]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e3510 S7Explicit.canonicalQ+((0:ℝ)*(e432 S7Explicit.canonicalQ)+(((213327/10000000):ℝ)*(e477 S7Explicit.canonicalQ)+(((154498521/10000000):ℝ)*(e492 S7Explicit.canonicalQ)+(0:ℝ)*(e432 S7Explicit.canonicalQ))))+(0:ℝ)+e2 S7Explicit.canonicalQ=0
    have hz := RootCriticalZeros.zero_3516
    dsimp only [e1,e2,e3305,e3307,e3511,e3512,e3513,e3514,e3515,e3516] at hz
    dsimp only [e2]
    linarith only [hz]
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e3541 S7Explicit.canonicalQ+((0:ℝ)*(e440 S7Explicit.canonicalQ)+(((213327/10000000):ℝ)*(e480 S7Explicit.canonicalQ)+(((154498521/10000000):ℝ)*(e495 S7Explicit.canonicalQ)+(0:ℝ)*(e440 S7Explicit.canonicalQ))))+(0:ℝ)+(e3547 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e3305,e3307,e3542,e3543,e3544,e3545,e3546,e3547]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e3560 S7Explicit.canonicalQ+((0:ℝ)*(e444 S7Explicit.canonicalQ)+(((213327/10000000):ℝ)*(e444 S7Explicit.canonicalQ)+(((154498521/10000000):ℝ)*(e444 S7Explicit.canonicalQ)+(0:ℝ)*(e444 S7Explicit.canonicalQ))))+((421591703201/100000000000000):ℝ)+e3569 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e3305,e3307,e3561,e3562,e3563,e3564,e3565,e3566,e3568,e3569]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e3582 S7Explicit.canonicalQ+((0:ℝ)*(e400 S7Explicit.canonicalQ)+(((63/5000000):ℝ)*(e446 S7Explicit.canonicalQ)+(((19/2000000):ℝ)*(e446 S7Explicit.canonicalQ)+(0:ℝ)*(e481 S7Explicit.canonicalQ))))+((3785201/100000000000000):ℝ)+e3593 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e3583,e3584,e3585,e3586,e3587,e3588,e3589,e3590,e3592,e3593]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e3617 S7Explicit.canonicalQ+((0:ℝ)*(e1897 S7Explicit.canonicalQ)+(((63/5000000):ℝ)*(e1919 S7Explicit.canonicalQ)+(((19/2000000):ℝ)*(e1926 S7Explicit.canonicalQ)+(0:ℝ)*(e1932 S7Explicit.canonicalQ))))+((8497/12500000000):ℝ)+(e3626 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e3584,e3586,e3618,e3619,e3620,e3621,e3622,e3623,e3625,e3626]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e3652 S7Explicit.canonicalQ+((0:ℝ)*(e413 S7Explicit.canonicalQ)+(((63/5000000):ℝ)*(e472 S7Explicit.canonicalQ)+(((19/2000000):ℝ)*(e3285 S7Explicit.canonicalQ)+(0:ℝ)*(e3288 S7Explicit.canonicalQ))))+(0:ℝ)+(e3658 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e3584,e3586,e3653,e3654,e3655,e3656,e3657,e3658]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e3684 S7Explicit.canonicalQ+((0:ℝ)*(e421 S7Explicit.canonicalQ)+(((63/5000000):ℝ)*(e456 S7Explicit.canonicalQ)+(((19/2000000):ℝ)*(e456 S7Explicit.canonicalQ)+(0:ℝ)*(e488 S7Explicit.canonicalQ))))+((-311419/10000000000000):ℝ)+(e3693 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e3584,e3586,e3685,e3686,e3687,e3688,e3689,e3690,e3692,e3693]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e3703 S7Explicit.canonicalQ+((0:ℝ)*(e1901 S7Explicit.canonicalQ)+(((63/5000000):ℝ)*(e1920 S7Explicit.canonicalQ)+(((19/2000000):ℝ)*(e1927 S7Explicit.canonicalQ)+(0:ℝ)*(e1933 S7Explicit.canonicalQ))))+((80239060229/100000000000000):ℝ)+e3712 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e3584,e3586,e3704,e3705,e3706,e3707,e3708,e3709,e3711,e3712]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e3735 S7Explicit.canonicalQ+((0:ℝ)*(e1909 S7Explicit.canonicalQ)+(((63/5000000):ℝ)*(e3282 S7Explicit.canonicalQ)+(((19/2000000):ℝ)*(e3286 S7Explicit.canonicalQ)+(0:ℝ)*(e3290 S7Explicit.canonicalQ))))+(0:ℝ)+(e3741 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e3584,e3586,e3736,e3737,e3738,e3739,e3740,e3741]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e3764 S7Explicit.canonicalQ+((0:ℝ)*(e1917 S7Explicit.canonicalQ)+(((63/5000000):ℝ)*(e1924 S7Explicit.canonicalQ)+(((19/2000000):ℝ)*(e1929 S7Explicit.canonicalQ)+(0:ℝ)*(e1938 S7Explicit.canonicalQ))))+((-59200441/50000000000000):ℝ)+(e3773 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e3584,e3586,e3765,e3766,e3767,e3768,e3769,e3770,e3772,e3773]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e3785 S7Explicit.canonicalQ+((0:ℝ)*(e432 S7Explicit.canonicalQ)+(((63/5000000):ℝ)*(e477 S7Explicit.canonicalQ)+(((19/2000000):ℝ)*(e492 S7Explicit.canonicalQ)+(0:ℝ)*(e432 S7Explicit.canonicalQ))))+(0:ℝ)+e2 S7Explicit.canonicalQ=0
    have hz := RootCriticalZeros.zero_3791
    dsimp only [e1,e2,e3584,e3586,e3786,e3787,e3788,e3789,e3790,e3791] at hz
    dsimp only [e2]
    linarith only [hz]
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e3816 S7Explicit.canonicalQ+((0:ℝ)*(e440 S7Explicit.canonicalQ)+(((63/5000000):ℝ)*(e480 S7Explicit.canonicalQ)+(((19/2000000):ℝ)*(e495 S7Explicit.canonicalQ)+(0:ℝ)*(e440 S7Explicit.canonicalQ))))+(0:ℝ)+(e3822 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e3584,e3586,e3817,e3818,e3819,e3820,e3821,e3822]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e3834 S7Explicit.canonicalQ+((0:ℝ)*(e444 S7Explicit.canonicalQ)+(((63/5000000):ℝ)*(e444 S7Explicit.canonicalQ)+(((19/2000000):ℝ)*(e444 S7Explicit.canonicalQ)+(0:ℝ)*(e444 S7Explicit.canonicalQ))))+((160469/10000000000000):ℝ)+e3843 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e3584,e3586,e3835,e3836,e3837,e3838,e3839,e3840,e3842,e3843]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e3855 S7Explicit.canonicalQ+(((71/10000000):ℝ)*(e400 S7Explicit.canonicalQ)+(((1/125000):ℝ)*(e446 S7Explicit.canonicalQ)+(((19/2500000):ℝ)*(e446 S7Explicit.canonicalQ)+((69/10000000):ℝ)*(e481 S7Explicit.canonicalQ))))+((11828271078147/100000000000000):ℝ)+e3872 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e3856,e3857,e3858,e3859,e3860,e3861,e3862,e3863,e3864,e3865,e3866,e3867,e3868,e3869,e3871,e3872]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e3891 S7Explicit.canonicalQ+(((71/10000000):ℝ)*(e1897 S7Explicit.canonicalQ)+(((1/125000):ℝ)*(e1919 S7Explicit.canonicalQ)+(((19/2500000):ℝ)*(e1926 S7Explicit.canonicalQ)+((69/10000000):ℝ)*(e1932 S7Explicit.canonicalQ))))+((-525445291519/50000000000000):ℝ)+(e3904 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e3857,e3859,e3862,e3865,e3892,e3893,e3894,e3895,e3896,e3897,e3898,e3899,e3900,e3901,e3903,e3904]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e3930 S7Explicit.canonicalQ+(((71/10000000):ℝ)*(e413 S7Explicit.canonicalQ)+(((1/125000):ℝ)*(e472 S7Explicit.canonicalQ)+(((19/2500000):ℝ)*(e3285 S7Explicit.canonicalQ)+((69/10000000):ℝ)*(e3288 S7Explicit.canonicalQ))))+((-1310502577823/50000000000000):ℝ)+(e3943 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e3857,e3859,e3862,e3865,e3931,e3932,e3933,e3934,e3935,e3936,e3937,e3938,e3939,e3940,e3942,e3943]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e3968 S7Explicit.canonicalQ+(((71/10000000):ℝ)*(e421 S7Explicit.canonicalQ)+(((1/125000):ℝ)*(e456 S7Explicit.canonicalQ)+(((19/2500000):ℝ)*(e456 S7Explicit.canonicalQ)+((69/10000000):ℝ)*(e488 S7Explicit.canonicalQ))))+((-794633205503/50000000000000):ℝ)+(e3981 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e3857,e3859,e3862,e3865,e3969,e3970,e3971,e3972,e3973,e3974,e3975,e3976,e3977,e3978,e3980,e3981]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e3987 S7Explicit.canonicalQ+(((71/10000000):ℝ)*(e1901 S7Explicit.canonicalQ)+(((1/125000):ℝ)*(e1920 S7Explicit.canonicalQ)+(((19/2500000):ℝ)*(e1927 S7Explicit.canonicalQ)+((69/10000000):ℝ)*(e1933 S7Explicit.canonicalQ))))+((265825701929/100000000000000):ℝ)+e4000 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e3857,e3859,e3862,e3865,e3988,e3989,e3990,e3991,e3992,e3993,e3994,e3995,e3996,e3997,e3999,e4000]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e4020 S7Explicit.canonicalQ+(((71/10000000):ℝ)*(e1909 S7Explicit.canonicalQ)+(((1/125000):ℝ)*(e3282 S7Explicit.canonicalQ)+(((19/2500000):ℝ)*(e3286 S7Explicit.canonicalQ)+((69/10000000):ℝ)*(e3290 S7Explicit.canonicalQ))))+((12268756267/12500000000000):ℝ)+(e4033 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e3857,e3859,e3862,e3865,e4021,e4022,e4023,e4024,e4025,e4026,e4027,e4028,e4029,e4030,e4032,e4033]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e4052 S7Explicit.canonicalQ+(((71/10000000):ℝ)*(e1917 S7Explicit.canonicalQ)+(((1/125000):ℝ)*(e1924 S7Explicit.canonicalQ)+(((19/2500000):ℝ)*(e1929 S7Explicit.canonicalQ)+((69/10000000):ℝ)*(e1938 S7Explicit.canonicalQ))))+((1766473381/2500000000000):ℝ)+(e4065 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e3857,e3859,e3862,e3865,e4053,e4054,e4055,e4056,e4057,e4058,e4059,e4060,e4061,e4062,e4064,e4065]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e4078 S7Explicit.canonicalQ+(((71/10000000):ℝ)*(e432 S7Explicit.canonicalQ)+(((1/125000):ℝ)*(e477 S7Explicit.canonicalQ)+(((19/2500000):ℝ)*(e492 S7Explicit.canonicalQ)+((69/10000000):ℝ)*(e432 S7Explicit.canonicalQ))))+((1005523598381/100000000000000):ℝ)+e4091 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e3857,e3859,e3862,e3865,e4079,e4080,e4081,e4082,e4083,e4084,e4085,e4086,e4087,e4088,e4090,e4091]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e4117 S7Explicit.canonicalQ+(((71/10000000):ℝ)*(e440 S7Explicit.canonicalQ)+(((1/125000):ℝ)*(e480 S7Explicit.canonicalQ)+(((19/2500000):ℝ)*(e495 S7Explicit.canonicalQ)+((69/10000000):ℝ)*(e440 S7Explicit.canonicalQ))))+((8810212357/5000000000000):ℝ)+(e4130 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e3857,e3859,e3862,e3865,e4118,e4119,e4120,e4121,e4122,e4123,e4124,e4125,e4126,e4127,e4129,e4130]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e4142 S7Explicit.canonicalQ+(((71/10000000):ℝ)*(e444 S7Explicit.canonicalQ)+(((1/125000):ℝ)*(e444 S7Explicit.canonicalQ)+(((19/2500000):ℝ)*(e444 S7Explicit.canonicalQ)+((69/10000000):ℝ)*(e444 S7Explicit.canonicalQ))))+((53387968641/100000000000000):ℝ)+e4155 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e3857,e3859,e3862,e3865,e4143,e4144,e4145,e4146,e4147,e4148,e4149,e4150,e4151,e4152,e4154,e4155]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e4166 S7Explicit.canonicalQ+((0:ℝ)*(e400 S7Explicit.canonicalQ)+(((119/10000000):ℝ)*(e446 S7Explicit.canonicalQ)+(((29/2500000):ℝ)*(e446 S7Explicit.canonicalQ)+(0:ℝ)*(e481 S7Explicit.canonicalQ))))+((520651/12500000000000):ℝ)+e4177 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e4167,e4168,e4169,e4170,e4171,e4172,e4173,e4174,e4176,e4177]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e4196 S7Explicit.canonicalQ+((0:ℝ)*(e1897 S7Explicit.canonicalQ)+(((119/10000000):ℝ)*(e1919 S7Explicit.canonicalQ)+(((29/2500000):ℝ)*(e1926 S7Explicit.canonicalQ)+(0:ℝ)*(e1932 S7Explicit.canonicalQ))))+((-50202183/5000000000000):ℝ)+(e4205 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e4168,e4170,e4197,e4198,e4199,e4200,e4201,e4202,e4204,e4205]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e4229 S7Explicit.canonicalQ+((0:ℝ)*(e413 S7Explicit.canonicalQ)+(((119/10000000):ℝ)*(e472 S7Explicit.canonicalQ)+(((29/2500000):ℝ)*(e3285 S7Explicit.canonicalQ)+(0:ℝ)*(e3288 S7Explicit.canonicalQ))))+(0:ℝ)+(e4235 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e4168,e4170,e4230,e4231,e4232,e4233,e4234,e4235]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e4259 S7Explicit.canonicalQ+((0:ℝ)*(e421 S7Explicit.canonicalQ)+(((119/10000000):ℝ)*(e456 S7Explicit.canonicalQ)+(((29/2500000):ℝ)*(e456 S7Explicit.canonicalQ)+(0:ℝ)*(e488 S7Explicit.canonicalQ))))+((-33557/1000000000000):ℝ)+(e4268 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e4168,e4170,e4260,e4261,e4262,e4263,e4264,e4265,e4267,e4268]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e4274 S7Explicit.canonicalQ+((0:ℝ)*(e1901 S7Explicit.canonicalQ)+(((119/10000000):ℝ)*(e1920 S7Explicit.canonicalQ)+(((29/2500000):ℝ)*(e1927 S7Explicit.canonicalQ)+(0:ℝ)*(e1933 S7Explicit.canonicalQ))))+((99689853169/4000000000000):ℝ)+e4283 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e4168,e4170,e4275,e4276,e4277,e4278,e4279,e4280,e4282,e4283]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e4302 S7Explicit.canonicalQ+((0:ℝ)*(e1909 S7Explicit.canonicalQ)+(((119/10000000):ℝ)*(e3282 S7Explicit.canonicalQ)+(((29/2500000):ℝ)*(e3286 S7Explicit.canonicalQ)+(0:ℝ)*(e3290 S7Explicit.canonicalQ))))+(0:ℝ)+(e4308 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e4168,e4170,e4303,e4304,e4305,e4306,e4307,e4308]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e4327 S7Explicit.canonicalQ+((0:ℝ)*(e1917 S7Explicit.canonicalQ)+(((119/10000000):ℝ)*(e1924 S7Explicit.canonicalQ)+(((29/2500000):ℝ)*(e1929 S7Explicit.canonicalQ)+(0:ℝ)*(e1938 S7Explicit.canonicalQ))))+((12313743/5000000000000):ℝ)+(e4336 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e4168,e4170,e4328,e4329,e4330,e4331,e4332,e4333,e4335,e4336]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e4348 S7Explicit.canonicalQ+((0:ℝ)*(e432 S7Explicit.canonicalQ)+(((119/10000000):ℝ)*(e477 S7Explicit.canonicalQ)+(((29/2500000):ℝ)*(e492 S7Explicit.canonicalQ)+(0:ℝ)*(e432 S7Explicit.canonicalQ))))+(0:ℝ)+e2 S7Explicit.canonicalQ=0
    have hz := RootCriticalZeros.zero_4354
    dsimp only [e1,e2,e4168,e4170,e4349,e4350,e4351,e4352,e4353,e4354] at hz
    dsimp only [e2]
    linarith only [hz]
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e4379 S7Explicit.canonicalQ+((0:ℝ)*(e440 S7Explicit.canonicalQ)+(((119/10000000):ℝ)*(e480 S7Explicit.canonicalQ)+(((29/2500000):ℝ)*(e495 S7Explicit.canonicalQ)+(0:ℝ)*(e440 S7Explicit.canonicalQ))))+(0:ℝ)+(e4385 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e4168,e4170,e4380,e4381,e4382,e4383,e4384,e4385]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e4397 S7Explicit.canonicalQ+((0:ℝ)*(e444 S7Explicit.canonicalQ)+(((119/10000000):ℝ)*(e444 S7Explicit.canonicalQ)+(((29/2500000):ℝ)*(e444 S7Explicit.canonicalQ)+(0:ℝ)*(e444 S7Explicit.canonicalQ))))+((1730029/100000000000000):ℝ)+e4406 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e4168,e4170,e4398,e4399,e4400,e4401,e4402,e4403,e4405,e4406]
    ring

end KuramotoCore.QuarterKernel.RootMass2
#print axioms KuramotoCore.QuarterKernel.RootMass2.gramCoefficients_eq
#print axioms KuramotoCore.QuarterKernel.RootMass2.remainder_identity
