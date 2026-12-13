import SmallArcGeometry
import SectorAssembly

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Current Quartic SectorTrial

def vertex (p : Point) : Four := fun k=>N*asMass p k
def corners (i : Fin 12) : Fin 4 → Four := fun j=>vertex (nodes i j)

theorem star_mass : vertex star=![1,1,QuarterKernel.WeakTangent.d,1] := by
  have hp := N_pos
  have he : ρ*N=1-QuarterKernel.WeakTangent.d := div_mul_cancel₀ _ hp.ne'
  have hw : N=3+QuarterKernel.WeakTangent.d := rfl
  funext i
  fin_cases i <;> norm_num [vertex,star,low,asMass,boxes] <;> linarith only [he,hw]

theorem vertex_blend {w : Four} (hs : ∑i,w i=1) (p : Fin 4 → Point) :
    blend w (fun j=>vertex (p j)) =
      fun k=>N*boxes (ws w (fun i=>(p i).x)) (ws w (fun i=>(p i).y))
        (ws w (fun i=>(p i).z)) k := by
  funext k
  unfold blend vertex asMass
  rw [ws_mul]
  apply congrArg (fun t=>N*t)
  fin_cases k
  · change ws w (fun i=>(1+2*(p i).x+(p i).z)/4)=(_+_+_)/4
    simp only [div_eq_mul_inv,ws_mul',ws_add,ws_mul,ws_const hs]
  · change ws w (fun i=>(1+2*(p i).y-(p i).z)/4)=(_+_-_)/4
    simp only [div_eq_mul_inv,ws_mul',ws_sub,ws_add,ws_mul,ws_const hs]
  · change ws w (fun i=>(1-2*(p i).x+(p i).z)/4)=(_-_+_)/4
    simp only [div_eq_mul_inv,ws_mul',ws_add,ws_sub,ws_mul,ws_const hs]
  · change ws w (fun i=>(1-2*(p i).y-(p i).z)/4)=(_-_-_)/4
    simp only [div_eq_mul_inv,ws_mul',ws_sub,ws_mul,ws_const hs]

theorem small_weights {n : ℕ} {G : Graph n} {D x y z : ℝ}
    (h : Residual G D x y z) (hd : D≤5/1000) :
    ∃(i : Fin 12) (w : Four),(∀j,0≤w j) ∧ ∑j,w j=1 ∧
      blend w (corners i)=(fun k=>N*boxes x y z k) := by
  obtain ⟨i,ht⟩ := in_nodes h hd
  obtain ⟨w,hw,hs,hx,hy,hz⟩ := tetra_weights ht
  have hvec : ![nodes i 0,nodes i 1,nodes i 2,nodes i 3]=nodes i := by
    funext k
    fin_cases k <;> rfl
  rw [hvec] at hx hy hz
  refine ⟨i,w,hw,hs,?_⟩
  unfold corners
  rw [vertex_blend hs,hx,hy,hz]

def Excludes (C : Fin 4 → Four) : Prop :=
  ∀{n : ℕ}, 0<n → ∀G : Graph n, S7Explicit.mu0*(n:ℝ)≤(minimumDegree G:ℝ)+1 →
    ∀(θ : Phase n) (j : Fin n → Fin 4), IsLocalMinimum G θ →
    (∀i,Sector (j i) (θ i)) → av (fun i=>Real.sin (4*θ i))=0 →
    ∀D : ℝ, 0<D → D≤5/1000 → av (fun i=>Real.cos (4*θ i))=1-D →
    ∀w : Four, (∀k,0≤w k) → ∑k,w k=1 → blend w C=(fun k=>N*mass j k) → False

theorem small_of_twelve (h : ∀i,Excludes (corners i)) :
    ∀n : ℕ, 2≤n → ∀G : Graph n, S7Explicit.mu0*(n:ℝ)<(minimumDegree G:ℝ)+1 →
      ∀D x y z, D≤5/1000 → Cells D x y z → ¬Residual G D x y z := by
  intro n hn G hd D x y z hu _ hr
  obtain ⟨i,w,hw,hs,hb⟩ := small_weights hr hu
  obtain ⟨θ,j,hl,_,hR,h0,hj,hm⟩ := hr.2.2.1.1
  rw [←hm] at hb
  have hD := QuarterKernel.WeakTangent.absolute_quarter_deficit_pos.trans hr.1
  exact h i (by omega) G hd.le θ j hl hj h0 D hD hu hR w hw hs hb

theorem critical_eq_of_twelve (h : ∀i,Excludes (corners i))
    (large : ∀j,CoversRange (atlas j) (5/1000) (1/10)) :
    criticalConnectivity=S7Explicit.mu0 :=
  critical_eq_of_atlas (small_of_twelve h) large

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.star_mass
#print axioms KuramotoCore.Round12.SmallArc.small_weights
#print axioms KuramotoCore.Round12.SmallArc.small_of_twelve
#print axioms KuramotoCore.Round12.SmallArc.critical_eq_of_twelve
