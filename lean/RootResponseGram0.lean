import RootMass0Vertex0
import RootMass0Vertex1
import RootMass0Vertex3
import RootMass0Response

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootResponseGram0
open RootMass0 RootAlgebraicIntervals

set_option maxHeartbeats 3000000 in
theorem cos_gram_0 (q : ℝ) :
    cosMatrix q 0=gramMatrix Vertex0.cosGram := by
  change ![![(e92 q),(e93 q),(e94 q),(e95 q),(e96 q)],![(e93 q),(e97 q),(e98 q),(e99 q),(e100 q)],![(e94 q),(e98 q),(e101 q),(e102 q),(e103 q)],![(e95 q),(e99 q),(e102 q),(e104 q),(e105 q)],![(e96 q),(e100 q),(e103 q),(e105 q),(e106 q)]]=gramMatrix Vertex0.cosGram
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cosMatrix,gramMatrix,Vertex0.cosGram,e92,e93,e94,e95,e96,e97,e98,e99,e100,e101,e102,e103,e104,e105,e106,Fin.sum_univ_succ]

set_option maxHeartbeats 3000000 in
theorem cos_gram_1 (q : ℝ) :
    cosMatrix q 1=gramMatrix Vertex1.cosGram := by
  change ![![(e149 q),(e150 q),(e151 q),(e152 q),(e153 q)],![(e150 q),(e154 q),(e155 q),(e156 q),(e157 q)],![(e151 q),(e155 q),(e158 q),(e159 q),(e160 q)],![(e152 q),(e156 q),(e159 q),(e161 q),(e162 q)],![(e153 q),(e157 q),(e160 q),(e162 q),(e163 q)]]=gramMatrix Vertex1.cosGram
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cosMatrix,gramMatrix,Vertex1.cosGram,e149,e150,e151,e152,e153,e154,e155,e156,e157,e158,e159,e160,e161,e162,e163,Fin.sum_univ_succ]

set_option maxHeartbeats 3000000 in
theorem cos_gram_3 (q : ℝ) :
    cosMatrix q 3=gramMatrix Vertex3.cosGram := by
  change ![![(e344 q),(e345 q),(e346 q),(e347 q),(e348 q)],![(e345 q),(e349 q),(e350 q),(e351 q),(e352 q)],![(e346 q),(e350 q),(e353 q),(e354 q),(e355 q)],![(e347 q),(e351 q),(e354 q),(e356 q),(e357 q)],![(e348 q),(e352 q),(e355 q),(e357 q),(e358 q)]]=gramMatrix Vertex3.cosGram
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cosMatrix,gramMatrix,Vertex3.cosGram,e344,e345,e346,e347,e348,e349,e350,e351,e352,e353,e354,e355,e356,e357,e358,Fin.sum_univ_succ]

set_option maxHeartbeats 3000000 in
theorem sin_gram_0 (q : ℝ) :
    sinMatrix q 0=gramMatrix Vertex0.sinGram := by
  change ![![(e107 q),(e108 q),(e109 q),(e110 q),(e111 q)],![(e108 q),(e112 q),(e113 q),(e114 q),(e115 q)],![(e109 q),(e113 q),(e116 q),(e117 q),(e118 q)],![(e110 q),(e114 q),(e117 q),(e119 q),(e120 q)],![(e111 q),(e115 q),(e118 q),(e120 q),(e121 q)]]=gramMatrix Vertex0.sinGram
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sinMatrix,gramMatrix,Vertex0.sinGram,e107,e108,e109,e110,e111,e112,e113,e114,e115,e116,e117,e118,e119,e120,e121,Fin.sum_univ_succ]

set_option maxHeartbeats 3000000 in
theorem sin_gram_1 (q : ℝ) :
    sinMatrix q 1=gramMatrix Vertex1.sinGram := by
  change ![![(e164 q),(e165 q),(e166 q),(e167 q),(e168 q)],![(e165 q),(e169 q),(e170 q),(e171 q),(e172 q)],![(e166 q),(e170 q),(e173 q),(e174 q),(e175 q)],![(e167 q),(e171 q),(e174 q),(e176 q),(e177 q)],![(e168 q),(e172 q),(e175 q),(e177 q),(e178 q)]]=gramMatrix Vertex1.sinGram
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sinMatrix,gramMatrix,Vertex1.sinGram,e164,e165,e166,e167,e168,e169,e170,e171,e172,e173,e174,e175,e176,e177,e178,Fin.sum_univ_succ]

set_option maxHeartbeats 3000000 in
theorem sin_gram_3 (q : ℝ) :
    sinMatrix q 3=gramMatrix Vertex3.sinGram := by
  change ![![(e359 q),(e360 q),(e361 q),(e362 q),(e363 q)],![(e360 q),(e364 q),(e365 q),(e366 q),(e367 q)],![(e361 q),(e365 q),(e368 q),(e369 q),(e370 q)],![(e362 q),(e366 q),(e369 q),(e371 q),(e372 q)],![(e363 q),(e367 q),(e370 q),(e372 q),(e373 q)]]=gramMatrix Vertex3.sinGram
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sinMatrix,gramMatrix,Vertex3.sinGram,e359,e360,e361,e362,e363,e364,e365,e366,e367,e368,e369,e370,e371,e372,e373,Fin.sum_univ_succ]

end KuramotoCore.QuarterKernel.RootResponseGram0
#print axioms KuramotoCore.QuarterKernel.RootResponseGram0.cos_gram_0
#print axioms KuramotoCore.QuarterKernel.RootResponseGram0.sin_gram_3
