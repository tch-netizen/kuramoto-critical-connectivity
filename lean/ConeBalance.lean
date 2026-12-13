import ConeDefs

noncomputable section
namespace KuramotoCore.Round12.Cone
open Hull

abbrev RMat := Fin 15 → Fin 15 → ℝ
def quad (v : Fin 15 → ℝ) (A : RMat) := dotProduct v (Matrix.mulVec A v)

variable (v : Fin 15 → ℝ)

theorem quad_add (A B : RMat) : quad v (fun i j=>A i j+B i j)=quad v A+quad v B := by
  simp only [quad,dotProduct,Matrix.mulVec,add_mul,mul_add,Finset.sum_add_distrib]

theorem quad_sub (A B : RMat) : quad v (fun i j=>A i j-B i j)=quad v A-quad v B := by
  simp only [quad,dotProduct,Matrix.mulVec,sub_mul,mul_sub,Finset.sum_sub_distrib]

theorem quad_const (c : ℝ) (A : RMat) : quad v (fun i j=>c*A i j)=c*quad v A := by
  simp only [quad,dotProduct,Matrix.mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem quad_sum (A : Fin 10 → RMat) : quad v (fun i j=>∑k,A k i j)=∑k,quad v (A k) := by
  simp only [quad,dotProduct,Matrix.mulVec,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun k i=>∑j,v i*(A k i j*v j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

theorem quad_rank (x y : Vec) :
    quad v (fun i j=>(x i:ℝ)*y j)=side x v*side y v := by
  simp only [quad,side,dotProduct,Matrix.mulVec,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem quad_rank_scaled (c : ℝ) (x y : Vec) :
    quad v (fun i j=>c*(x i:ℝ)*y j)=c*side x v*side y v := by
  rw [mul_assoc c,← quad_rank]
  rw [← quad_const v c]
  simp only [mul_assoc]

theorem quad_flip (x y : Vec) :
    quad v (fun i j=>(x j:ℝ)*y i)=side y v*side x v := by
  rw [← quad_rank]
  simp only [mul_comm]

theorem side_basis (k : Fin 15) : side (basis k) v=v k := by
  simp [side,dotProduct,basis]

theorem balanced_quad (p : Cert) (hp : p.Balanced) :
    10000*(quad v (castEntries p.D)+quad v (castEntries p.M)+
      p.gap*v 0*v 0+(∑a,∑b,(p.lam a b:ℝ)*side (p.Z a) v*side (p.Z b) v)-
      side p.H v*v 8-v 8*side p.H v) =
      p.mu*(side p.W v*v 0+v 0*side p.W v) := by
  have he (i j : Fin 15) := congrArg (fun a : ℤ=>(a:ℝ)) (hp i j)
  simp only [Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_sum,Int.cast_ofNat,
    Int.cast_natCast] at he
  have hh := congrArg (quad v) (funext (fun i=>funext (he i)))
  simp_rw [quad_const,quad_add,quad_sub,quad_add,quad_sum] at hh
  simpa only [quad_rank_scaled,quad_rank,quad_flip,side_basis,castEntries] using hh

theorem strict_price (p : Cert) (hp : p.Valid) (h0 : v 0=1)
    (hs : v 8=0) (hz : ∀a,0≤side (p.Z a) v) :
    quad v (castEntries p.D) < 2*((p.mu:ℝ)/10000)*side p.W v := by
  have hh := balanced_quad v p hp.budget
  rw [hs,h0] at hh
  have hM : 0≤quad v (castEntries p.M) := by
    simpa only [star_trivial] using hp.hM.2 v
  have hZ : 0≤∑a,∑b,(p.lam a b:ℝ)*side (p.Z a) v*side (p.Z b) v :=
    Finset.sum_nonneg (fun a _=>Finset.sum_nonneg (fun b _=>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hz a)) (hz b)))
  have hg : (0:ℝ)<p.gap := by exact_mod_cast hp.margin
  linarith only [hh,hM,hZ,hg]

end KuramotoCore.Round12.Cone
end

#print axioms KuramotoCore.Round12.Cone.strict_price
