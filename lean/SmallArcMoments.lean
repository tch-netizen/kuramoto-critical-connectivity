import SmallArcIntegral

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Arc Quartic
open Current (Four Sector)

variable {n : ℕ}

def V (P : Fin n → Point) := integ (fun i=>(P i).D)
def sineM (P : Fin n → Point) := groupInt P Point.x
def lossM (P : Fin n → Point) := groupInt P (fun U=>U.D*U.N)
def vCap : ℝ := 2391/1000000
def totalCap : ℝ := 38253/10000

structure Aligned (P : Fin n → Point) : Prop where
  size : 0<n
  valid : ∀i,(P i).Valid
  sine : integ (fun i=>(P i).x)=integ (fun i=>(P i).D*(P i).phi)
  upper : integ (fun i=>(P i).D*(P i).u)≤vCap
  pos : 0<V P
  bound : V P≤3382/1000000

def Tracks (θ : Phase n) (P : Fin n → Point) :=
  ∀i,Real.cos (θ i)=FCos 0 (P i) ∧ Real.sin (θ i)=FSin 0 (P i)

theorem u_range {U : Point} (h : U.Valid) : 7071/10000≤U.u ∧ U.u≤1 := by
  constructor
  · apply le_of_sq_le_sq _ h.pos.le
    have hh := pow_le_pow_left₀ (abs_nonneg _) h.sector 2
    rw [sq_abs] at hh
    linarith only [h.circ,hh]
  · apply le_of_sq_le_sq _ zero_le_one
    linarith only [h.circ,sq_nonneg U.x]

theorem N_range {U : Point} (h : U.Valid) : 0≤U.N ∧ U.N≤83/100 := by
  have hu := h.pos
  unfold Point.N
  refine ⟨by positivity,(div_le_iff₀ (by positivity : 0<U.u*(1+U.u))).mpr ?_⟩
  have hh := (u_range h).1
  linarith only [hh,pow_le_pow_left₀ (by norm_num) hh 2]

theorem Aligned.loss_nonneg {P : Fin n → Point} (h : Aligned P) (k : Fin 4) :
    0≤lossM P k :=
  int_nonneg (fun i=>mul_nonneg (mark_nonneg _ _)
    (mul_nonneg (h.valid i).D_nonneg (N_range (h.valid i)).1))

theorem Aligned.loss_le {P : Fin n → Point} (h : Aligned P) :
    ∑k,lossM P k≤83/100*V P := by
  unfold lossM V
  rw [group_sum,←int_mul]
  apply int_le
  intro i
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (N_range (h.valid i)).2 (h.valid i).D_nonneg

theorem aligned_of_density (hn : 0<n) (P : Fin n → Point) (hv : ∀i,(P i).Valid)
    (hs : integ (fun i=>(P i).x)=integ (fun i=>(P i).D*(P i).phi))
    (hp : 0 < integ (fun i=>(P i).D*(P i).u))
    (hu : integ (fun i=>(P i).D*(P i).u)≤vCap) : Aligned P := by
  refine ⟨hn,hv,hs,hu,lt_of_lt_of_le hp ?_,?_⟩
  · apply int_le
    intro i
    exact mul_le_of_le_one_right (hv i).D_nonneg (u_range (hv i)).2
  · have hh : integ (fun i=>(P i).D*(7071/10000))≤vCap :=
      le_trans (int_le (fun i=>mul_le_mul_of_nonneg_left (u_range (hv i)).1
        (hv i).D_nonneg)) hu
    rw [int_mul'] at hh
    unfold vCap at hh
    unfold V
    linarith only [hh]

theorem points_of_sectors (hn : 0<n) (θ : Phase n) (j : Fin n → Fin 4)
    (hj : ∀i,Sector (j i) (θ i)) (hs : av (fun i=>Real.sin (4*θ i))=0)
    {D : ℝ} (hd : 0<D) (hu : D≤5/1000)
    (hR : av (fun i=>Real.cos (4*θ i))=1-D) :
    ∃P : Fin n → Point,Aligned P ∧ Tracks θ P ∧ boxesOf P=(fun k=>N*Current.mass j k) := by
  choose t m he ht using hj
  have he' (i : Fin n) : θ i=0+QuarterSupport.angle (j i)+t i+2*Real.pi*(m i:ℝ) := by
    rw [zero_add]; exact he i
  have hf := QuarterOffsets.fourth_trig_of_decomposition θ 0 j m t he'
  simp only [sub_zero] at hf
  let P := fun i=>atOffset (j i) (t i)
  have hv (i : Fin n) : (P i).Valid := atOffset_valid _ _ (ht i)
  have hw (i : Fin n) : (P i).D*(P i).u=(1-Real.cos (4*θ i))/8 := by
    rw [(hf i).1,show 4*t i=2*(2*t i) by ring,Real.cos_two_mul']
    have hh := Real.sin_sq_add_cos_sq (2*t i)
    simp only [Point.D,P,atOffset,Real.sin_two_mul] at hh ⊢
    linarith only [hh]
  have hvu : integ (fun i=>(P i).D*(P i).u)=N*D/8 := by
    simp only [integ,hw,div_eq_mul_inv,av_mul',av_sub,av_const hn,hR]
    ring
  have hφ (i : Fin n) : (P i).D*(P i).phi=(P i).x-Real.sin (4*θ i)/4 := by
    rw [(hf i).2]
    exact atOffset_phi _ _ (ht i)
  refine ⟨P,aligned_of_density hn P hv ?_ ?_ ?_,?_,?_⟩
  · simp only [integ,hφ,av_sub,div_eq_mul_inv,av_mul',hs,zero_mul,sub_zero]
  · rw [hvu]
    exact div_pos (mul_pos N_pos hd) (by norm_num)
  · rw [hvu]
    unfold vCap
    linarith only [mul_le_mul N_bounds.2 hu hd.le (by norm_num : (0:ℝ)≤38253/10000)]
  · intro i
    simpa only [sub_zero] using atOffset_angle _ _ _ _ _ (he' i)
  · exact boxes_eq P

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.Aligned.loss_le
#print axioms KuramotoCore.Round12.SmallArc.points_of_sectors
