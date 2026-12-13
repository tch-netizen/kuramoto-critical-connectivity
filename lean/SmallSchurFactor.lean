import SmallSchurForms

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Current (Four)

open Arc

def SchurGram.weight (c : SchurGram) (a : SchurData) (k : Fin 3) :=
  (c.w k:ℝ)/(c.d*a.den:ℝ)

def SchurGram.xx (c : SchurGram) (k : Fin 3) (i : Fin 4) := (c.X k i:ℝ)
def SchurGram.yy (c : SchurGram) (k : Fin 3) (i : Fin 4) := (c.Y k i:ℝ)

theorem weighted_cast {a : SchurData} {c : SchurGram} (h : a.Square c)
    (X Y : Fin 3 → Fin 4 → ℤ) (i j : Fin 4) (m : ℤ)
    (hM : ∑k,c.w k*X k i*Y k j=(c.d:ℤ)*m) :
    weightedForm (c.weight a) (fun k i=>(X k i:ℝ)) (fun k i=>(Y k i:ℝ)) i j=(m:ℝ)/a.den := by
  have hd : (c.d:ℝ)≠0 := ne_of_gt (by exact_mod_cast h.2.1)
  have he := congrArg (fun n : ℤ=>(n:ℝ)) hM
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast] at he
  simp only [weightedForm,SchurGram.weight,div_mul_eq_mul_div,←Finset.sum_div]
  rw [he,mul_div_mul_left _ _ hd]

theorem SchurData.factor {a : SchurData} {c : SchurGram} (h : a.Square c) :
    weightedForm (c.weight a) c.xx c.xx=(fun i j=>a.matrix i j-a.gamma) ∧
    weightedForm (c.weight a) c.xx c.yy=(fun i j=>a.q j-if i=j then 1 else 0) ∧
    weightedForm (c.weight a) c.yy c.yy=a.proj := by
  obtain ⟨h₁,h₂,h₃⟩ := h.2.2.2.2
  have hd : (a.den:ℝ)≠0 := ne_of_gt (by exact_mod_cast h.1)
  refine ⟨?_,?_,?_⟩
  · funext i j
    refine (weighted_cast h c.X c.X i j _ (h₁ i j)).trans ?_
    rw [Int.cast_sub,sub_div]
    rfl
  · funext i j
    refine (weighted_cast h c.X c.Y i j _ (h₂ i j)).trans ?_
    rw [Int.cast_sub,sub_div]
    unfold SchurData.q
    split <;> simp [hd]
  · funext i j
    exact weighted_cast h c.Y c.Y i j _ (h₃ i j)

theorem SchurData.estimate {a : SchurData} {c : SchurGram} (h : a.Square c) (s z : Four) :
    dotProduct s z - bil a.matrix s s ≤ bil a.proj z z/4+
      (∑i,s i)*dotProduct a.q z - a.gamma*(∑i,s i)^2 := by
  have hp : 0≤∑k,c.weight a k*(dotProduct (c.xx k) s+dotProduct (c.yy k) z/2)^2 :=
    Finset.sum_nonneg (fun k _=>mul_nonneg
      (div_nonneg (Int.cast_nonneg.mpr (h.2.2.1 k)) (by positivity)) (sq_nonneg _))
  have he : (∑k,c.weight a k*(dotProduct (c.xx k) s+dotProduct (c.yy k) z/2)^2)=
      bil (weightedForm (c.weight a) c.xx c.xx) s s+
      bil (weightedForm (c.weight a) c.xx c.yy) s z+
      bil (weightedForm (c.weight a) c.yy c.yy) z z/4 := by
    rw [weighted_bil,weighted_bil,weighted_bil,Finset.sum_div,←Finset.sum_add_distrib,
      ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  obtain ⟨h₁,h₂,h₃⟩ := factor h
  rw [he,h₁,h₂,h₃,bil_shift,bil_linear] at hp
  linarith only [hp]

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.SchurData.estimate
