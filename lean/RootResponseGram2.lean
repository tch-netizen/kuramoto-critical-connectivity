import RootMass2Vertex0
import RootMass2Vertex1
import RootMass2Vertex3
import RootMass2Response

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootResponseGram2
open RootMass2 RootAlgebraicIntervals

set_option maxHeartbeats 3000000 in
theorem cos_gram_0 (q : ℝ) :
    cosMatrix q 0=gramMatrix Vertex0.cosGram := by
  change ![![(e3016 q),(e3017 q),(e3018 q),(e3019 q),(e3020 q)],![(e3017 q),(e3021 q),(e3022 q),(e3023 q),(e3024 q)],![(e3018 q),(e3022 q),(e3025 q),(e3026 q),(e3027 q)],![(e3019 q),(e3023 q),(e3026 q),(e3028 q),(e3029 q)],![(e3020 q),(e3024 q),(e3027 q),(e3029 q),(e3030 q)]]=gramMatrix Vertex0.cosGram
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cosMatrix,gramMatrix,Vertex0.cosGram,e3016,e3017,e3018,e3019,e3020,e3021,e3022,e3023,e3024,e3025,e3026,e3027,e3028,e3029,e3030,Fin.sum_univ_succ]

set_option maxHeartbeats 3000000 in
theorem cos_gram_1 (q : ℝ) :
    cosMatrix q 1=gramMatrix Vertex1.cosGram := by
  change ![![(e3071 q),(e3072 q),(e3073 q),(e3074 q),(e3075 q)],![(e3072 q),(e3076 q),(e3077 q),(e3078 q),(e3079 q)],![(e3073 q),(e3077 q),(e3080 q),(e3081 q),(e3082 q)],![(e3074 q),(e3078 q),(e3081 q),(e3083 q),(e3084 q)],![(e3075 q),(e3079 q),(e3082 q),(e3084 q),(e3085 q)]]=gramMatrix Vertex1.cosGram
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cosMatrix,gramMatrix,Vertex1.cosGram,e3071,e3072,e3073,e3074,e3075,e3076,e3077,e3078,e3079,e3080,e3081,e3082,e3083,e3084,e3085,Fin.sum_univ_succ]

set_option maxHeartbeats 3000000 in
theorem cos_gram_3 (q : ℝ) :
    cosMatrix q 3=gramMatrix Vertex3.cosGram := by
  change ![![(e3236 q),(e3237 q),(e3238 q),(e3239 q),(e3240 q)],![(e3237 q),(e3241 q),(e3242 q),(e3243 q),(e3244 q)],![(e3238 q),(e3242 q),(e3245 q),(e3246 q),(e3247 q)],![(e3239 q),(e3243 q),(e3246 q),(e3248 q),(e3249 q)],![(e3240 q),(e3244 q),(e3247 q),(e3249 q),(e3250 q)]]=gramMatrix Vertex3.cosGram
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cosMatrix,gramMatrix,Vertex3.cosGram,e3236,e3237,e3238,e3239,e3240,e3241,e3242,e3243,e3244,e3245,e3246,e3247,e3248,e3249,e3250,Fin.sum_univ_succ]

set_option maxHeartbeats 3000000 in
theorem sin_gram_0 (q : ℝ) :
    sinMatrix q 0=gramMatrix Vertex0.sinGram := by
  change ![![(e3031 q),(e3032 q),(e3033 q),(e3034 q),(e3035 q)],![(e3032 q),(e3036 q),(e3037 q),(e3038 q),(e3039 q)],![(e3033 q),(e3037 q),(e3040 q),(e3041 q),(e3042 q)],![(e3034 q),(e3038 q),(e3041 q),(e3043 q),(e3044 q)],![(e3035 q),(e3039 q),(e3042 q),(e3044 q),(e3045 q)]]=gramMatrix Vertex0.sinGram
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sinMatrix,gramMatrix,Vertex0.sinGram,e3031,e3032,e3033,e3034,e3035,e3036,e3037,e3038,e3039,e3040,e3041,e3042,e3043,e3044,e3045,Fin.sum_univ_succ]

set_option maxHeartbeats 3000000 in
theorem sin_gram_1 (q : ℝ) :
    sinMatrix q 1=gramMatrix Vertex1.sinGram := by
  change ![![(e3086 q),(e3087 q),(e3088 q),(e3089 q),(e3090 q)],![(e3087 q),(e3091 q),(e3092 q),(e3093 q),(e3094 q)],![(e3088 q),(e3092 q),(e3095 q),(e3096 q),(e3097 q)],![(e3089 q),(e3093 q),(e3096 q),(e3098 q),(e3099 q)],![(e3090 q),(e3094 q),(e3097 q),(e3099 q),(e3100 q)]]=gramMatrix Vertex1.sinGram
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sinMatrix,gramMatrix,Vertex1.sinGram,e3086,e3087,e3088,e3089,e3090,e3091,e3092,e3093,e3094,e3095,e3096,e3097,e3098,e3099,e3100,Fin.sum_univ_succ]

set_option maxHeartbeats 3000000 in
theorem sin_gram_3 (q : ℝ) :
    sinMatrix q 3=gramMatrix Vertex3.sinGram := by
  change ![![(e3251 q),(e3252 q),(e3253 q),(e3254 q),(e3255 q)],![(e3252 q),(e3256 q),(e3257 q),(e3258 q),(e3259 q)],![(e3253 q),(e3257 q),(e3260 q),(e3261 q),(e3262 q)],![(e3254 q),(e3258 q),(e3261 q),(e3263 q),(e3264 q)],![(e3255 q),(e3259 q),(e3262 q),(e3264 q),(e3265 q)]]=gramMatrix Vertex3.sinGram
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sinMatrix,gramMatrix,Vertex3.sinGram,e3251,e3252,e3253,e3254,e3255,e3256,e3257,e3258,e3259,e3260,e3261,e3262,e3263,e3264,e3265,Fin.sum_univ_succ]

end KuramotoCore.QuarterKernel.RootResponseGram2
#print axioms KuramotoCore.QuarterKernel.RootResponseGram2.cos_gram_0
#print axioms KuramotoCore.QuarterKernel.RootResponseGram2.sin_gram_3
