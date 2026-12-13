import RootMass0Coefficients
import RootCriticalZeros0

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootMass0
open RootAlgebraicIntervals

noncomputable def gramCoefficients : Fin 4→Fin 10→ℝ := ![![(50572477/10000000000000),(-2361498317/3125000000000),0,(-131505949/50000000000000),(90712015973/3125000000000),0,(451910131/2500000000000),0,0,(41951681/100000000000000)],![(4420863283/50000000000000),(2324565749/50000000000000),0,(-24117400419/25000000000000),(3495745301/100000000000000),0,(-12714688733/50000000000000),0,0,(263774530907/100000000000000)],![(12816000502701/100000000000000),(5959591026733/50000000000000),0,(-96381902237/12500000000000),(3042528936389/100000000000000),0,(-22541795263/6250000000000),0,0,(5827246003/50000000000000)],![(194789/800000000000),(245973/25000000000000),(-59193/1562500000000),(-5704037/50000000000000),(3819028813/100000000000000),(-13383133531/50000000000000),(-162681/3125000000000),(718969277701/20000000000000),(4735211/25000000000000),(15383601/100000000000000)]]

set_option maxHeartbeats 4000000 in
theorem gramCoefficients_eq (i : Fin 4) (m : Fin 10) :
    gramCoefficients i m=matrixCoefficients (gramMatrix (remainderGram i)) m := by
  fin_cases i <;> fin_cases m
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((50572477/10000000000000):ℝ)=(0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+(((3729/10000000):ℝ)*((3729/10000000):ℝ)+((-22177/10000000):ℝ)*((-22177/10000000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((-2361498317/3125000000000):ℝ)=((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+(((3729/10000000):ℝ)*((3/500000):ℝ)+((-22177/10000000):ℝ)*((425939/2500000):ℝ))))+((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+(((3/500000):ℝ)*((3729/10000000):ℝ)+((425939/2500000):ℝ)*((-22177/10000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+(((3729/10000000):ℝ)*(0:ℝ)+((-22177/10000000):ℝ)*(0:ℝ))))+((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+((0:ℝ)*((3729/10000000):ℝ)+(0:ℝ)*((-22177/10000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((-131505949/50000000000000):ℝ)=((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+(((3729/10000000):ℝ)*((-929/2500000):ℝ)+((-22177/10000000):ℝ)*((1061/2000000):ℝ))))+((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+(((-929/2500000):ℝ)*((3729/10000000):ℝ)+((1061/2000000):ℝ)*((-22177/10000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((90712015973/3125000000000):ℝ)=(0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+(((3/500000):ℝ)*((3/500000):ℝ)+((425939/2500000):ℝ)*((425939/2500000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+(((3/500000):ℝ)*(0:ℝ)+((425939/2500000):ℝ)*(0:ℝ))))+((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+((0:ℝ)*((3/500000):ℝ)+(0:ℝ)*((425939/2500000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((451910131/2500000000000):ℝ)=((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+(((3/500000):ℝ)*((-929/2500000):ℝ)+((425939/2500000):ℝ)*((1061/2000000):ℝ))))+((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+(((-929/2500000):ℝ)*((3/500000):ℝ)+((1061/2000000):ℝ)*((425939/2500000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=(0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+(0:ℝ)*(0:ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+((0:ℝ)*((-929/2500000):ℝ)+(0:ℝ)*((1061/2000000):ℝ))))+((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+(((-929/2500000):ℝ)*(0:ℝ)+((1061/2000000):ℝ)*(0:ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((41951681/100000000000000):ℝ)=(0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+(((-929/2500000):ℝ)*((-929/2500000):ℝ)+((1061/2000000):ℝ)*((1061/2000000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((4420863283/50000000000000):ℝ)=(0:ℝ)*(0:ℝ)+(((-4469/10000000):ℝ)*((-4469/10000000):ℝ)+(((-237/5000000):ℝ)*((-237/5000000):ℝ)+((-93923/10000000):ℝ)*((-93923/10000000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((2324565749/50000000000000):ℝ)=((0:ℝ)*(0:ℝ)+(((-4469/10000000):ℝ)*((-1/10000000):ℝ)+(((-237/5000000):ℝ)*((5357/1000000):ℝ)+((-93923/10000000):ℝ)*((-1251/500000):ℝ))))+((0:ℝ)*(0:ℝ)+(((-1/10000000):ℝ)*((-4469/10000000):ℝ)+(((5357/1000000):ℝ)*((-237/5000000):ℝ)+((-1251/500000):ℝ)*((-93923/10000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=((0:ℝ)*(0:ℝ)+(((-4469/10000000):ℝ)*(0:ℝ)+(((-237/5000000):ℝ)*(0:ℝ)+((-93923/10000000):ℝ)*(0:ℝ))))+((0:ℝ)*(0:ℝ)+((0:ℝ)*((-4469/10000000):ℝ)+((0:ℝ)*((-237/5000000):ℝ)+(0:ℝ)*((-93923/10000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((-24117400419/25000000000000):ℝ)=((0:ℝ)*(0:ℝ)+(((-4469/10000000):ℝ)*((-817/10000000):ℝ)+(((-237/5000000):ℝ)*((2523/10000000):ℝ)+((-93923/10000000):ℝ)*((513583/10000000):ℝ))))+((0:ℝ)*(0:ℝ)+(((-817/10000000):ℝ)*((-4469/10000000):ℝ)+(((2523/10000000):ℝ)*((-237/5000000):ℝ)+((513583/10000000):ℝ)*((-93923/10000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((3495745301/100000000000000):ℝ)=(0:ℝ)*(0:ℝ)+(((-1/10000000):ℝ)*((-1/10000000):ℝ)+(((5357/1000000):ℝ)*((5357/1000000):ℝ)+((-1251/500000):ℝ)*((-1251/500000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=((0:ℝ)*(0:ℝ)+(((-1/10000000):ℝ)*(0:ℝ)+(((5357/1000000):ℝ)*(0:ℝ)+((-1251/500000):ℝ)*(0:ℝ))))+((0:ℝ)*(0:ℝ)+((0:ℝ)*((-1/10000000):ℝ)+((0:ℝ)*((5357/1000000):ℝ)+(0:ℝ)*((-1251/500000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((-12714688733/50000000000000):ℝ)=((0:ℝ)*(0:ℝ)+(((-1/10000000):ℝ)*((-817/10000000):ℝ)+(((5357/1000000):ℝ)*((2523/10000000):ℝ)+((-1251/500000):ℝ)*((513583/10000000):ℝ))))+((0:ℝ)*(0:ℝ)+(((-817/10000000):ℝ)*((-1/10000000):ℝ)+(((2523/10000000):ℝ)*((5357/1000000):ℝ)+((513583/10000000):ℝ)*((-1251/500000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=(0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+(0:ℝ)*(0:ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=((0:ℝ)*(0:ℝ)+((0:ℝ)*((-817/10000000):ℝ)+((0:ℝ)*((2523/10000000):ℝ)+(0:ℝ)*((513583/10000000):ℝ))))+((0:ℝ)*(0:ℝ)+(((-817/10000000):ℝ)*(0:ℝ)+(((2523/10000000):ℝ)*(0:ℝ)+((513583/10000000):ℝ)*(0:ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((263774530907/100000000000000):ℝ)=(0:ℝ)*(0:ℝ)+(((-817/10000000):ℝ)*((-817/10000000):ℝ)+(((2523/10000000):ℝ)*((2523/10000000):ℝ)+((513583/10000000):ℝ)*((513583/10000000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((12816000502701/100000000000000):ℝ)=(0:ℝ)*(0:ℝ)+(((-103/5000000):ℝ)*((-103/5000000):ℝ)+(((-201587/10000000):ℝ)*((-201587/10000000):ℝ)+((-446783/1250000):ℝ)*((-446783/1250000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((5959591026733/50000000000000):ℝ)=((0:ℝ)*(0:ℝ)+(((-103/5000000):ℝ)*((-7/2500000):ℝ)+(((-201587/10000000):ℝ)*((426249/10000000):ℝ)+((-446783/1250000):ℝ)*((-845701/5000000):ℝ))))+((0:ℝ)*(0:ℝ)+(((-7/2500000):ℝ)*((-103/5000000):ℝ)+(((426249/10000000):ℝ)*((-201587/10000000):ℝ)+((-845701/5000000):ℝ)*((-446783/1250000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=((0:ℝ)*(0:ℝ)+(((-103/5000000):ℝ)*(0:ℝ)+(((-201587/10000000):ℝ)*(0:ℝ)+((-446783/1250000):ℝ)*(0:ℝ))))+((0:ℝ)*(0:ℝ)+((0:ℝ)*((-103/5000000):ℝ)+((0:ℝ)*((-201587/10000000):ℝ)+(0:ℝ)*((-446783/1250000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((-96381902237/12500000000000):ℝ)=((0:ℝ)*(0:ℝ)+(((-103/5000000):ℝ)*((-291/400000):ℝ)+(((-201587/10000000):ℝ)*((2017/5000000):ℝ)+((-446783/1250000):ℝ)*((21527/2000000):ℝ))))+((0:ℝ)*(0:ℝ)+(((-291/400000):ℝ)*((-103/5000000):ℝ)+(((2017/5000000):ℝ)*((-201587/10000000):ℝ)+((21527/2000000):ℝ)*((-446783/1250000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((3042528936389/100000000000000):ℝ)=(0:ℝ)*(0:ℝ)+(((-7/2500000):ℝ)*((-7/2500000):ℝ)+(((426249/10000000):ℝ)*((426249/10000000):ℝ)+((-845701/5000000):ℝ)*((-845701/5000000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=((0:ℝ)*(0:ℝ)+(((-7/2500000):ℝ)*(0:ℝ)+(((426249/10000000):ℝ)*(0:ℝ)+((-845701/5000000):ℝ)*(0:ℝ))))+((0:ℝ)*(0:ℝ)+((0:ℝ)*((-7/2500000):ℝ)+((0:ℝ)*((426249/10000000):ℝ)+(0:ℝ)*((-845701/5000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((-22541795263/6250000000000):ℝ)=((0:ℝ)*(0:ℝ)+(((-7/2500000):ℝ)*((-291/400000):ℝ)+(((426249/10000000):ℝ)*((2017/5000000):ℝ)+((-845701/5000000):ℝ)*((21527/2000000):ℝ))))+((0:ℝ)*(0:ℝ)+(((-291/400000):ℝ)*((-7/2500000):ℝ)+(((2017/5000000):ℝ)*((426249/10000000):ℝ)+((21527/2000000):ℝ)*((-845701/5000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=(0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+(0:ℝ)*(0:ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0:ℝ)=((0:ℝ)*(0:ℝ)+((0:ℝ)*((-291/400000):ℝ)+((0:ℝ)*((2017/5000000):ℝ)+(0:ℝ)*((21527/2000000):ℝ))))+((0:ℝ)*(0:ℝ)+(((-291/400000):ℝ)*(0:ℝ)+(((2017/5000000):ℝ)*(0:ℝ)+((21527/2000000):ℝ)*(0:ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((5827246003/50000000000000):ℝ)=(0:ℝ)*(0:ℝ)+(((-291/400000):ℝ)*((-291/400000):ℝ)+(((2017/5000000):ℝ)*((2017/5000000):ℝ)+((21527/2000000):ℝ)*((21527/2000000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((194789/800000000000):ℝ)=((97/625000):ℝ)*((97/625000):ℝ)+(((1171/2500000):ℝ)*((1171/2500000):ℝ)+(((-1/1250000):ℝ)*((-1/1250000):ℝ)+((-1/10000000):ℝ)*((-1/10000000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((245973/25000000000000):ℝ)=(((97/625000):ℝ)*((1/5000000):ℝ)+(((1171/2500000):ℝ)*((-1/5000000):ℝ)+(((-1/1250000):ℝ)*((-61393/10000000):ℝ)+((-1/10000000):ℝ)*((-3533/5000000):ℝ))))+(((1/5000000):ℝ)*((97/625000):ℝ)+(((-1/5000000):ℝ)*((1171/2500000):ℝ)+(((-61393/10000000):ℝ)*((-1/1250000):ℝ)+((-3533/5000000):ℝ)*((-1/10000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((-59193/1562500000000):ℝ)=(((97/625000):ℝ)*(0:ℝ)+(((1171/2500000):ℝ)*(0:ℝ)+(((-1/1250000):ℝ)*((-229/10000000):ℝ)+((-1/10000000):ℝ)*((237001/1250000):ℝ))))+((0:ℝ)*((97/625000):ℝ)+((0:ℝ)*((1171/2500000):ℝ)+(((-229/10000000):ℝ)*((-1/1250000):ℝ)+((237001/1250000):ℝ)*((-1/10000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((-5704037/50000000000000):ℝ)=(((97/625000):ℝ)*((1597/5000000):ℝ)+(((1171/2500000):ℝ)*((-569/2500000):ℝ)+(((-1/1250000):ℝ)*((21/5000000):ℝ)+((-1/10000000):ℝ)*((1/2000000):ℝ))))+(((1597/5000000):ℝ)*((97/625000):ℝ)+(((-569/2500000):ℝ)*((1171/2500000):ℝ)+(((21/5000000):ℝ)*((-1/1250000):ℝ)+((1/2000000):ℝ)*((-1/10000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((3819028813/100000000000000):ℝ)=((1/5000000):ℝ)*((1/5000000):ℝ)+(((-1/5000000):ℝ)*((-1/5000000):ℝ)+(((-61393/10000000):ℝ)*((-61393/10000000):ℝ)+((-3533/5000000):ℝ)*((-3533/5000000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((-13383133531/50000000000000):ℝ)=(((1/5000000):ℝ)*(0:ℝ)+(((-1/5000000):ℝ)*(0:ℝ)+(((-61393/10000000):ℝ)*((-229/10000000):ℝ)+((-3533/5000000):ℝ)*((237001/1250000):ℝ))))+((0:ℝ)*((1/5000000):ℝ)+((0:ℝ)*((-1/5000000):ℝ)+(((-229/10000000):ℝ)*((-61393/10000000):ℝ)+((237001/1250000):ℝ)*((-3533/5000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((-162681/3125000000000):ℝ)=(((1/5000000):ℝ)*((1597/5000000):ℝ)+(((-1/5000000):ℝ)*((-569/2500000):ℝ)+(((-61393/10000000):ℝ)*((21/5000000):ℝ)+((-3533/5000000):ℝ)*((1/2000000):ℝ))))+(((1597/5000000):ℝ)*((1/5000000):ℝ)+(((-569/2500000):ℝ)*((-1/5000000):ℝ)+(((21/5000000):ℝ)*((-61393/10000000):ℝ)+((1/2000000):ℝ)*((-3533/5000000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((718969277701/20000000000000):ℝ)=(0:ℝ)*(0:ℝ)+((0:ℝ)*(0:ℝ)+(((-229/10000000):ℝ)*((-229/10000000):ℝ)+((237001/1250000):ℝ)*((237001/1250000):ℝ)))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((4735211/25000000000000):ℝ)=((0:ℝ)*((1597/5000000):ℝ)+((0:ℝ)*((-569/2500000):ℝ)+(((-229/10000000):ℝ)*((21/5000000):ℝ)+((237001/1250000):ℝ)*((1/2000000):ℝ))))+(((1597/5000000):ℝ)*(0:ℝ)+(((-569/2500000):ℝ)*(0:ℝ)+(((21/5000000):ℝ)*((-229/10000000):ℝ)+((1/2000000):ℝ)*((237001/1250000):ℝ))))
    norm_num
  · simp only [matrixCoefficients,gramMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((15383601/100000000000000):ℝ)=((1597/5000000):ℝ)*((1597/5000000):ℝ)+(((-569/2500000):ℝ)*((-569/2500000):ℝ)+(((21/5000000):ℝ)*((21/5000000):ℝ)+((1/2000000):ℝ)*((1/2000000):ℝ)))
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
    change e508 S7Explicit.canonicalQ+((0:ℝ)*(e400 S7Explicit.canonicalQ)+((0:ℝ)*(e446 S7Explicit.canonicalQ)+(((157415709/10000000):ℝ)*(e446 S7Explicit.canonicalQ)+((1/250000):ℝ)*(e481 S7Explicit.canonicalQ))))+((50572477/10000000000000):ℝ)+e519 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e509,e510,e511,e512,e513,e514,e515,e516,e518,e519]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e541 S7Explicit.canonicalQ+((0:ℝ)*(e405 S7Explicit.canonicalQ)+((0:ℝ)*(e450 S7Explicit.canonicalQ)+(((157415709/10000000):ℝ)*(e469 S7Explicit.canonicalQ)+((1/250000):ℝ)*(e483 S7Explicit.canonicalQ))))+((-2361498317/3125000000000):ℝ)+(e550 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e510,e512,e542,e543,e544,e545,e546,e547,e549,e550]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e577 S7Explicit.canonicalQ+((0:ℝ)*(e413 S7Explicit.canonicalQ)+((0:ℝ)*(e453 S7Explicit.canonicalQ)+(((157415709/10000000):ℝ)*(e472 S7Explicit.canonicalQ)+((1/250000):ℝ)*(e486 S7Explicit.canonicalQ))))+(0:ℝ)+(e583 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e510,e512,e578,e579,e580,e581,e582,e583]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e610 S7Explicit.canonicalQ+((0:ℝ)*(e421 S7Explicit.canonicalQ)+((0:ℝ)*(e456 S7Explicit.canonicalQ)+(((157415709/10000000):ℝ)*(e456 S7Explicit.canonicalQ)+((1/250000):ℝ)*(e488 S7Explicit.canonicalQ))))+((-131505949/50000000000000):ℝ)+(e619 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e510,e512,e611,e612,e613,e614,e615,e616,e618,e619]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e627 S7Explicit.canonicalQ+((0:ℝ)*(e422 S7Explicit.canonicalQ)+((0:ℝ)*(e458 S7Explicit.canonicalQ)+(((157415709/10000000):ℝ)*(e422 S7Explicit.canonicalQ)+((1/250000):ℝ)*(e458 S7Explicit.canonicalQ))))+((90712015973/3125000000000):ℝ)+e636 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e510,e512,e628,e629,e630,e631,e632,e633,e635,e636]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e658 S7Explicit.canonicalQ+((0:ℝ)*(e425 S7Explicit.canonicalQ)+((0:ℝ)*(e462 S7Explicit.canonicalQ)+(((157415709/10000000):ℝ)*(e475 S7Explicit.canonicalQ)+((1/250000):ℝ)*(e490 S7Explicit.canonicalQ))))+(0:ℝ)+(e664 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e510,e512,e659,e660,e661,e662,e663,e664]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e686 S7Explicit.canonicalQ+((0:ℝ)*(e428 S7Explicit.canonicalQ)+((0:ℝ)*(e466 S7Explicit.canonicalQ)+(((157415709/10000000):ℝ)*(e428 S7Explicit.canonicalQ)+((1/250000):ℝ)*(e466 S7Explicit.canonicalQ))))+((451910131/2500000000000):ℝ)+(e695 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e510,e512,e687,e688,e689,e690,e691,e692,e694,e695]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e708 S7Explicit.canonicalQ+((0:ℝ)*(e432 S7Explicit.canonicalQ)+((0:ℝ)*(e432 S7Explicit.canonicalQ)+(((157415709/10000000):ℝ)*(e477 S7Explicit.canonicalQ)+((1/250000):ℝ)*(e492 S7Explicit.canonicalQ))))+(0:ℝ)+e2 S7Explicit.canonicalQ=0
    have hz := RootCriticalZeros.zero_714
    dsimp only [e1,e2,e510,e512,e709,e710,e711,e712,e713,e714] at hz
    dsimp only [e2]
    linarith only [hz]
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e741 S7Explicit.canonicalQ+((0:ℝ)*(e440 S7Explicit.canonicalQ)+((0:ℝ)*(e440 S7Explicit.canonicalQ)+(((157415709/10000000):ℝ)*(e480 S7Explicit.canonicalQ)+((1/250000):ℝ)*(e495 S7Explicit.canonicalQ))))+(0:ℝ)+(e747 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e510,e512,e742,e743,e744,e745,e746,e747]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e760 S7Explicit.canonicalQ+((0:ℝ)*(e444 S7Explicit.canonicalQ)+((0:ℝ)*(e444 S7Explicit.canonicalQ)+(((157415709/10000000):ℝ)*(e444 S7Explicit.canonicalQ)+((1/250000):ℝ)*(e444 S7Explicit.canonicalQ))))+((41951681/100000000000000):ℝ)+e769 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e510,e512,e761,e762,e763,e764,e765,e766,e768,e769]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e784 S7Explicit.canonicalQ+((0:ℝ)*(e400 S7Explicit.canonicalQ)+((0:ℝ)*(e446 S7Explicit.canonicalQ)+(((63/1000000):ℝ)*(e446 S7Explicit.canonicalQ)+((49/5000000):ℝ)*(e481 S7Explicit.canonicalQ))))+((4420863283/50000000000000):ℝ)+e795 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e785,e786,e787,e788,e789,e790,e791,e792,e794,e795]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e823 S7Explicit.canonicalQ+((0:ℝ)*(e405 S7Explicit.canonicalQ)+((0:ℝ)*(e450 S7Explicit.canonicalQ)+(((63/1000000):ℝ)*(e469 S7Explicit.canonicalQ)+((49/5000000):ℝ)*(e483 S7Explicit.canonicalQ))))+((2324565749/50000000000000):ℝ)+(e832 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e786,e788,e824,e825,e826,e827,e828,e829,e831,e832]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e856 S7Explicit.canonicalQ+((0:ℝ)*(e413 S7Explicit.canonicalQ)+((0:ℝ)*(e453 S7Explicit.canonicalQ)+(((63/1000000):ℝ)*(e472 S7Explicit.canonicalQ)+((49/5000000):ℝ)*(e486 S7Explicit.canonicalQ))))+(0:ℝ)+(e862 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e786,e788,e857,e858,e859,e860,e861,e862]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e888 S7Explicit.canonicalQ+((0:ℝ)*(e421 S7Explicit.canonicalQ)+((0:ℝ)*(e456 S7Explicit.canonicalQ)+(((63/1000000):ℝ)*(e456 S7Explicit.canonicalQ)+((49/5000000):ℝ)*(e488 S7Explicit.canonicalQ))))+((-24117400419/25000000000000):ℝ)+(e897 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e786,e788,e889,e890,e891,e892,e893,e894,e896,e897]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e909 S7Explicit.canonicalQ+((0:ℝ)*(e422 S7Explicit.canonicalQ)+((0:ℝ)*(e458 S7Explicit.canonicalQ)+(((63/1000000):ℝ)*(e422 S7Explicit.canonicalQ)+((49/5000000):ℝ)*(e458 S7Explicit.canonicalQ))))+((3495745301/100000000000000):ℝ)+e918 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e786,e788,e910,e911,e912,e913,e914,e915,e917,e918]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e941 S7Explicit.canonicalQ+((0:ℝ)*(e425 S7Explicit.canonicalQ)+((0:ℝ)*(e462 S7Explicit.canonicalQ)+(((63/1000000):ℝ)*(e475 S7Explicit.canonicalQ)+((49/5000000):ℝ)*(e490 S7Explicit.canonicalQ))))+(0:ℝ)+(e947 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e786,e788,e942,e943,e944,e945,e946,e947]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e972 S7Explicit.canonicalQ+((0:ℝ)*(e428 S7Explicit.canonicalQ)+((0:ℝ)*(e466 S7Explicit.canonicalQ)+(((63/1000000):ℝ)*(e428 S7Explicit.canonicalQ)+((49/5000000):ℝ)*(e466 S7Explicit.canonicalQ))))+((-12714688733/50000000000000):ℝ)+(e981 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e786,e788,e973,e974,e975,e976,e977,e978,e980,e981]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e991 S7Explicit.canonicalQ+((0:ℝ)*(e432 S7Explicit.canonicalQ)+((0:ℝ)*(e432 S7Explicit.canonicalQ)+(((63/1000000):ℝ)*(e477 S7Explicit.canonicalQ)+((49/5000000):ℝ)*(e492 S7Explicit.canonicalQ))))+(0:ℝ)+e2 S7Explicit.canonicalQ=0
    have hz := RootCriticalZeros.zero_997
    dsimp only [e1,e2,e786,e788,e992,e993,e994,e995,e996,e997] at hz
    dsimp only [e2]
    linarith only [hz]
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e1020 S7Explicit.canonicalQ+((0:ℝ)*(e440 S7Explicit.canonicalQ)+((0:ℝ)*(e440 S7Explicit.canonicalQ)+(((63/1000000):ℝ)*(e480 S7Explicit.canonicalQ)+((49/5000000):ℝ)*(e495 S7Explicit.canonicalQ))))+(0:ℝ)+(e1026 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e786,e788,e1021,e1022,e1023,e1024,e1025,e1026]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e1038 S7Explicit.canonicalQ+((0:ℝ)*(e444 S7Explicit.canonicalQ)+((0:ℝ)*(e444 S7Explicit.canonicalQ)+(((63/1000000):ℝ)*(e444 S7Explicit.canonicalQ)+((49/5000000):ℝ)*(e444 S7Explicit.canonicalQ))))+((263774530907/100000000000000):ℝ)+e1047 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e786,e788,e1039,e1040,e1041,e1042,e1043,e1044,e1046,e1047]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e1059 S7Explicit.canonicalQ+((0:ℝ)*(e400 S7Explicit.canonicalQ)+((0:ℝ)*(e446 S7Explicit.canonicalQ)+(((199/2500000):ℝ)*(e446 S7Explicit.canonicalQ)+((367/5000000):ℝ)*(e481 S7Explicit.canonicalQ))))+((12816000502701/100000000000000):ℝ)+e1070 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e1060,e1061,e1062,e1063,e1064,e1065,e1066,e1067,e1069,e1070]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e1095 S7Explicit.canonicalQ+((0:ℝ)*(e405 S7Explicit.canonicalQ)+((0:ℝ)*(e450 S7Explicit.canonicalQ)+(((199/2500000):ℝ)*(e469 S7Explicit.canonicalQ)+((367/5000000):ℝ)*(e483 S7Explicit.canonicalQ))))+((5959591026733/50000000000000):ℝ)+(e1104 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e1061,e1063,e1096,e1097,e1098,e1099,e1100,e1101,e1103,e1104]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e1129 S7Explicit.canonicalQ+((0:ℝ)*(e413 S7Explicit.canonicalQ)+((0:ℝ)*(e453 S7Explicit.canonicalQ)+(((199/2500000):ℝ)*(e472 S7Explicit.canonicalQ)+((367/5000000):ℝ)*(e486 S7Explicit.canonicalQ))))+(0:ℝ)+(e1135 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e1061,e1063,e1130,e1131,e1132,e1133,e1134,e1135]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e1160 S7Explicit.canonicalQ+((0:ℝ)*(e421 S7Explicit.canonicalQ)+((0:ℝ)*(e456 S7Explicit.canonicalQ)+(((199/2500000):ℝ)*(e456 S7Explicit.canonicalQ)+((367/5000000):ℝ)*(e488 S7Explicit.canonicalQ))))+((-96381902237/12500000000000):ℝ)+(e1169 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e1061,e1063,e1161,e1162,e1163,e1164,e1165,e1166,e1168,e1169]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e1181 S7Explicit.canonicalQ+((0:ℝ)*(e422 S7Explicit.canonicalQ)+((0:ℝ)*(e458 S7Explicit.canonicalQ)+(((199/2500000):ℝ)*(e422 S7Explicit.canonicalQ)+((367/5000000):ℝ)*(e458 S7Explicit.canonicalQ))))+((3042528936389/100000000000000):ℝ)+e1190 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e1061,e1063,e1182,e1183,e1184,e1185,e1186,e1187,e1189,e1190]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e1215 S7Explicit.canonicalQ+((0:ℝ)*(e425 S7Explicit.canonicalQ)+((0:ℝ)*(e462 S7Explicit.canonicalQ)+(((199/2500000):ℝ)*(e475 S7Explicit.canonicalQ)+((367/5000000):ℝ)*(e490 S7Explicit.canonicalQ))))+(0:ℝ)+(e1221 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e1061,e1063,e1216,e1217,e1218,e1219,e1220,e1221]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e1246 S7Explicit.canonicalQ+((0:ℝ)*(e428 S7Explicit.canonicalQ)+((0:ℝ)*(e466 S7Explicit.canonicalQ)+(((199/2500000):ℝ)*(e428 S7Explicit.canonicalQ)+((367/5000000):ℝ)*(e466 S7Explicit.canonicalQ))))+((-22541795263/6250000000000):ℝ)+(e1255 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e1061,e1063,e1247,e1248,e1249,e1250,e1251,e1252,e1254,e1255]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e1267 S7Explicit.canonicalQ+((0:ℝ)*(e432 S7Explicit.canonicalQ)+((0:ℝ)*(e432 S7Explicit.canonicalQ)+(((199/2500000):ℝ)*(e477 S7Explicit.canonicalQ)+((367/5000000):ℝ)*(e492 S7Explicit.canonicalQ))))+(0:ℝ)+e2 S7Explicit.canonicalQ=0
    have hz := RootCriticalZeros.zero_1273
    dsimp only [e1,e2,e1061,e1063,e1268,e1269,e1270,e1271,e1272,e1273] at hz
    dsimp only [e2]
    linarith only [hz]
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e1298 S7Explicit.canonicalQ+((0:ℝ)*(e440 S7Explicit.canonicalQ)+((0:ℝ)*(e440 S7Explicit.canonicalQ)+(((199/2500000):ℝ)*(e480 S7Explicit.canonicalQ)+((367/5000000):ℝ)*(e495 S7Explicit.canonicalQ))))+(0:ℝ)+(e1304 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e1061,e1063,e1299,e1300,e1301,e1302,e1303,e1304]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e1316 S7Explicit.canonicalQ+((0:ℝ)*(e444 S7Explicit.canonicalQ)+((0:ℝ)*(e444 S7Explicit.canonicalQ)+(((199/2500000):ℝ)*(e444 S7Explicit.canonicalQ)+((367/5000000):ℝ)*(e444 S7Explicit.canonicalQ))))+((5827246003/50000000000000):ℝ)+e1325 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e1061,e1063,e1317,e1318,e1319,e1320,e1321,e1322,e1324,e1325]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e1337 S7Explicit.canonicalQ+(((47/5000000):ℝ)*(e400 S7Explicit.canonicalQ)+(((581/10000000):ℝ)*(e446 S7Explicit.canonicalQ)+(((589/10000000):ℝ)*(e446 S7Explicit.canonicalQ)+((47/5000000):ℝ)*(e481 S7Explicit.canonicalQ))))+((194789/800000000000):ℝ)+e1353 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e1338,e1339,e1340,e1341,e1342,e1343,e1344,e1345,e1346,e1347,e1348,e1349,e1350,e1352,e1353]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e1377 S7Explicit.canonicalQ+(((47/5000000):ℝ)*(e405 S7Explicit.canonicalQ)+(((581/10000000):ℝ)*(e450 S7Explicit.canonicalQ)+(((589/10000000):ℝ)*(e469 S7Explicit.canonicalQ)+((47/5000000):ℝ)*(e483 S7Explicit.canonicalQ))))+((245973/25000000000000):ℝ)+(e1390 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e1339,e1341,e1344,e1378,e1379,e1380,e1381,e1382,e1383,e1384,e1385,e1386,e1387,e1389,e1390]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e1418 S7Explicit.canonicalQ+(((47/5000000):ℝ)*(e413 S7Explicit.canonicalQ)+(((581/10000000):ℝ)*(e453 S7Explicit.canonicalQ)+(((589/10000000):ℝ)*(e472 S7Explicit.canonicalQ)+((47/5000000):ℝ)*(e486 S7Explicit.canonicalQ))))+((-59193/1562500000000):ℝ)+(e1431 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e1339,e1341,e1344,e1419,e1420,e1421,e1422,e1423,e1424,e1425,e1426,e1427,e1428,e1430,e1431]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e1456 S7Explicit.canonicalQ+(((47/5000000):ℝ)*(e421 S7Explicit.canonicalQ)+(((581/10000000):ℝ)*(e456 S7Explicit.canonicalQ)+(((589/10000000):ℝ)*(e456 S7Explicit.canonicalQ)+((47/5000000):ℝ)*(e488 S7Explicit.canonicalQ))))+((-5704037/50000000000000):ℝ)+(e1469 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e1339,e1341,e1344,e1457,e1458,e1459,e1460,e1461,e1462,e1463,e1464,e1465,e1466,e1468,e1469]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e1480 S7Explicit.canonicalQ+(((47/5000000):ℝ)*(e422 S7Explicit.canonicalQ)+(((581/10000000):ℝ)*(e458 S7Explicit.canonicalQ)+(((589/10000000):ℝ)*(e422 S7Explicit.canonicalQ)+((47/5000000):ℝ)*(e458 S7Explicit.canonicalQ))))+((3819028813/100000000000000):ℝ)+e1493 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e1339,e1341,e1344,e1481,e1482,e1483,e1484,e1485,e1486,e1487,e1488,e1489,e1490,e1492,e1493]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e1518 S7Explicit.canonicalQ+(((47/5000000):ℝ)*(e425 S7Explicit.canonicalQ)+(((581/10000000):ℝ)*(e462 S7Explicit.canonicalQ)+(((589/10000000):ℝ)*(e475 S7Explicit.canonicalQ)+((47/5000000):ℝ)*(e490 S7Explicit.canonicalQ))))+((-13383133531/50000000000000):ℝ)+(e1531 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e1339,e1341,e1344,e1519,e1520,e1521,e1522,e1523,e1524,e1525,e1526,e1527,e1528,e1530,e1531]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e1555 S7Explicit.canonicalQ+(((47/5000000):ℝ)*(e428 S7Explicit.canonicalQ)+(((581/10000000):ℝ)*(e466 S7Explicit.canonicalQ)+(((589/10000000):ℝ)*(e428 S7Explicit.canonicalQ)+((47/5000000):ℝ)*(e466 S7Explicit.canonicalQ))))+((-162681/3125000000000):ℝ)+(e1568 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e1339,e1341,e1344,e1556,e1557,e1558,e1559,e1560,e1561,e1562,e1563,e1564,e1565,e1567,e1568]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e1581 S7Explicit.canonicalQ+(((47/5000000):ℝ)*(e432 S7Explicit.canonicalQ)+(((581/10000000):ℝ)*(e432 S7Explicit.canonicalQ)+(((589/10000000):ℝ)*(e477 S7Explicit.canonicalQ)+((47/5000000):ℝ)*(e492 S7Explicit.canonicalQ))))+((718969277701/20000000000000):ℝ)+e1594 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e1339,e1341,e1344,e1582,e1583,e1584,e1585,e1586,e1587,e1588,e1589,e1590,e1591,e1593,e1594]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e1620 S7Explicit.canonicalQ+(((47/5000000):ℝ)*(e440 S7Explicit.canonicalQ)+(((581/10000000):ℝ)*(e440 S7Explicit.canonicalQ)+(((589/10000000):ℝ)*(e480 S7Explicit.canonicalQ)+((47/5000000):ℝ)*(e495 S7Explicit.canonicalQ))))+((4735211/25000000000000):ℝ)+(e1633 S7Explicit.canonicalQ+0)=0
    dsimp only [e1,e2,e1339,e1341,e1344,e1621,e1622,e1623,e1624,e1625,e1626,e1627,e1628,e1629,e1630,e1632,e1633]
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change e1645 S7Explicit.canonicalQ+(((47/5000000):ℝ)*(e444 S7Explicit.canonicalQ)+(((581/10000000):ℝ)*(e444 S7Explicit.canonicalQ)+(((589/10000000):ℝ)*(e444 S7Explicit.canonicalQ)+((47/5000000):ℝ)*(e444 S7Explicit.canonicalQ))))+((15383601/100000000000000):ℝ)+e1657 S7Explicit.canonicalQ=0
    dsimp only [e1,e2,e1339,e1341,e1344,e1646,e1647,e1648,e1649,e1650,e1651,e1652,e1653,e1654,e1656,e1657]
    ring

end KuramotoCore.QuarterKernel.RootMass0
#print axioms KuramotoCore.QuarterKernel.RootMass0.gramCoefficients_eq
#print axioms KuramotoCore.QuarterKernel.RootMass0.remainder_identity
