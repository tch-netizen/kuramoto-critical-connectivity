import GaugeQuarticKeys
import QuarticNormalize

noncomputable section
namespace KuramotoCore.Round12.Quartic.Gauge

variable {n : ℕ}

def Aligned (θ : Phase n) : Prop := av (fun i => Real.sin (4*θ i))=0

def tone (θ : Phase n) (a : ℤ) (i : Fin n) := (a:ℝ)*θ i/2

theorem fourth_mean {θ : Phase n} (ha : Aligned θ) (a : ℤ) (b : ℝ) :
    av (fun i => Real.cos (tone θ (fourth a) i+b))=
    av (fun i => Real.cos (tone θ a i+b)) := by
  by_cases h : a= -8
  · subst a
    have hp (i : Fin n) : tone θ 8 i=4*θ i := by unfold tone; push_cast; ring
    have hm (i : Fin n) : tone θ (-8) i= -(4*θ i) := by unfold tone; push_cast; ring
    rw [show fourth (-8)=8 by rfl]
    unfold Aligned at ha
    simp only [hp,hm,Real.cos_add,Real.cos_neg,Real.sin_neg,av_sub,av_mul']
    have hn : av (fun i => -Real.sin (4*θ i))=0 := by
      simpa only [neg_one_mul,ha,mul_zero] using av_mul (-1) (fun i => Real.sin (4*θ i))
    rw [ha,hn]
  · rw [fourth,if_neg h]

/-- The first two coordinates are independent of the edge. -/
theorem value_as_waves (G : Graph n) (θ : Phase n) (e : Bool) (a b c d : ℤ) :
    value G θ (e,a,b,c,d) =
      av fun x=>av fun y=>wt G e x y*(av fun z=>av fun w=>
        Real.cos (tone θ a z+tone θ b w+tone θ c x+tone θ d y)) := by
  rw [value,av_exchange]
  refine av_congr (fun x=>av_congr (fun y=>?_))
  rw [←av_mul]
  refine av_congr (fun z=>?_ )
  rw [←av_mul]
  refine av_congr fun w=>?_
  unfold tone
  congr 2
  ring

theorem fourth_head (G : Graph n) {θ : Phase n} (ha : Aligned θ)
    (e : Bool) (a b c d : ℤ) :
    value G θ (e,fourth a,fourth b,c,d)=value G θ (e,a,b,c,d) := by
  rw [value_as_waves,value_as_waves]
  refine av_congr (fun x=>av_congr (fun y=>?_))
  congr 1
  calc
    _ = av (fun z=>av (fun w=>Real.cos (tone θ (fourth a) z+
        tone θ b w+tone θ c x+tone θ d y))) := by
      apply av_congr
      intro z
      convert fourth_mean ha b (tone θ (fourth a) z+tone θ c x+tone θ d y) using 1 <;>
        congr 1 <;> funext w <;> congr 1 <;> ring
    _ = _ := by
      rw [av_comm,av_comm (fun z w=>Real.cos (tone θ a z+tone θ b w+tone θ c x+tone θ d y))]
      apply av_congr
      intro w
      simp only [add_assoc]
      exact fourth_mean ha a _

theorem pair_exchange (G : Graph n) (θ : Phase n) (a b c d : ℤ) :
    value G θ (false,a,b,c,d)=value G θ (false,c,d,a,b) := by
  simp only [value,wt,Bool.false_eq_true,↓reduceIte,one_mul]
  rw [av_exchange]
  refine av_congr (fun x=>av_congr (fun y=>av_congr (fun z=>av_congr (fun w=>?_))))
  congr 1
  ring

theorem value_chooseFourth (G : Graph n) {θ : Phase n} (ha : Aligned θ) (k : Key) :
    value G θ (chooseFourth k)=value G θ k := by
  obtain ⟨e,a,b,c,d⟩ := k
  cases e
  · simp only [chooseFourth,Bool.false_eq_true,↓reduceIte]
    rw [fourth_head G ha,pair_exchange,fourth_head G ha,pair_exchange]
  · exact fourth_head G ha true a b c d

theorem value_normKey (G : Graph n) {θ : Phase n} (ha : Aligned θ) (k : Key) :
    value G θ (normKey k)=value G θ k := by
  simp only [normKey]
  split <;> simp only [value_sort,value_chooseFourth G ha,value_neg]

end KuramotoCore.Round12.Quartic.Gauge
end

#print axioms KuramotoCore.Round12.Quartic.Gauge.value_normKey
