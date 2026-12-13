import HullDefs

noncomputable section
namespace KuramotoCore.Round12.Hull
open Quartic Real

variable {n m : ℕ}

theorem mean_sum (v : Fin n → Fin m → ℝ) :
    av (fun i=>∑k,v i k)=∑k,av (fun i=>v i k) := by
  simp only [av,← Finset.sum_div]
  rw [Finset.sum_comm]

theorem mean_dot (w : Fin m → ℝ) (v : Fin n → Fin m → ℝ) :
    av (fun i=>dotProduct w (v i))=dotProduct w (fun k=>av (fun i=>v i k)) := by
  simp only [dotProduct,mean_sum,av_mul]

theorem mean_bil (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin n → Fin m → ℝ) (hA : A.PosSemidef) :
    0 ≤ av (fun i=>av (fun j=>dotProduct (v i) (A.mulVec (v j)))) := by
  let w := fun k=>av (fun i=>v i k)
  have hh (i : Fin n) : av (fun j=>dotProduct (v i) (A.mulVec (v j))) =
      dotProduct (A.mulVec w) (v i) := by
    rw [mean_dot,dotProduct_comm (A.mulVec w)]
    apply congrArg (dotProduct (v i))
    funext k
    exact mean_dot (A k) v
  simp_rw [hh]
  rw [mean_dot,dotProduct_comm]
  simpa only [star_trivial] using hA.2 w

def body (D : Data) (x y : ℝ) :=
  sin (2*x)*sin (2*y)*dotProduct (b5 x) (D.M.mulVec (b5 y))

theorem mean_body (θ : Phase n) (D : Data) (hD : D.Valid) :
    0 ≤ av (fun i=>av (fun j=>body D (θ i) (θ j))) := by
  let v := fun i=>sin (2*θ i) • (b5 (θ i))
  have he (i j : Fin n) : body D (θ i) (θ j)=dotProduct (v i) (D.M.mulVec (v j)) := by
    simp only [v,body,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    ring
  simp_rw [he]
  exact mean_bil _ _ hD.M_psd

def head (D : Data) (x y : ℝ) := sin (2*x)^2*dotProduct (D.J x) (e y)

theorem mean_head (hn : 0<n) (θ : Phase n) {X Y Z R : ℝ}
    (hX : av (fun i=>cos (θ i))=X)
    (hY : av (fun i=>sin (θ i))=Y)
    (hZ : av (fun i=>cos (2*θ i))=Z)
    (hR : av (fun i=>cos (4*θ i))=R)
    (hs : av (fun i=>sin (4*θ i))=0)
    (D : Data) (x : ℝ) :
    av (fun j=>head D x (θ j))=sin (2*x)^2*dotProduct (D.J x) ![1,X,Y,Z,R,0] := by
  have he : (fun k=>av (fun j=>e (θ j) k))=![1,X,Y,Z,R,0] := by
    funext k
    fin_cases k
    · exact av_const hn 1
    · exact hX
    · exact hY
    · exact hZ
    · exact hR
    · exact hs
  unfold head
  rw [av_mul,mean_dot,he]

def free (x y : ℝ) := sin (2*x)*sin (2*y)*cos (2*(x-y))

theorem mean_u_sq (hn : 0<n) (θ : Phase n) {R : ℝ}
    (hR : av (fun i=>cos (4*θ i))=R) :
    av (fun i=>sin (2*θ i)^2)=(1-R)/2 := by
  have hh (x : ℝ) : sin (2*x)^2=(1-cos (4*x))*(1/2) := by
    rw [show 4*x=2*(2*x) by ring,cos_two_mul]
    linear_combination sin_sq_add_cos_sq (2*x)
  simp_rw [hh]
  rw [av_mul',av_sub,av_const hn,hR]
  ring

theorem mean_free (hn : 0<n) (θ : Phase n) {R : ℝ}
    (hR : av (fun i=>cos (4*θ i))=R)
    (hs : av (fun i=>sin (4*θ i))=0) :
    av (fun i=>av (fun j=>free (θ i) (θ j)))=((1-R)/2)^2 := by
  have he (x y : ℝ) : free x y=
      (sin (4*x)*(1/2))*(sin (4*y)*(1/2))+sin (2*x)^2*sin (2*y)^2 := by
    unfold free
    rw [mul_sub,cos_sub,show 4*x=2*(2*x) by ring,show 4*y=2*(2*y) by ring,
      sin_two_mul (2*x),sin_two_mul (2*y)]
    ring
  simp_rw [he,av_add]
  rw [av_prod,av_prod,av_mul',hs,mean_u_sq hn θ hR]
  ring

end KuramotoCore.Round12.Hull
end

#print axioms KuramotoCore.Round12.Hull.mean_body
#print axioms KuramotoCore.Round12.Hull.mean_free
