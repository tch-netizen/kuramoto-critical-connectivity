import KernelBasin
import QuarterDerivatives
import QuarterTilt

/-! Connecting the actual Kuramoto force with the directional test.
A Euclidean realization of the quotient tangent space is specified by
a linear map L onto the mean-zero vectors. Only the *first* derivative
identity is requested of the vector field. Higher identities are proved. -/

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace
namespace Dynamics.Quarter

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Realizes (f : ChartFlow E) (G : Graph n) (θ : Phase n)
    (L : E →ₗ[ℝ] Phase n) : Prop where
  inj : Function.Injective L
  zeroSum : ∀ x, ∑ i, L x i = 0
  onto : ∀ v : Phase n, ∑ i, v i = 0 → ∃ x, L x = v
  force : ∀ x v, ⟪v,f.F x⟫_ℝ = - first G (θ + L x) (L v)

variable {f : ChartFlow E} {G : Graph n} {θ : Phase n} {L : E →ₗ[ℝ] Phase n}

theorem Realizes.nonconstant (q : Realizes f G θ L) {e : E} (he : e ≠ 0) :
    ∃ i j, L e i ≠ L e j := by
  by_contra! h
  apply he
  apply q.inj
  rw [map_zero]
  funext i
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  have hz := q.zeroSum e
  have ha : (∑ j, L e j) = ∑ _ : Fin n, L e i := Finset.sum_congr rfl (fun j _ => h j i)
  rw [ha,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hn

theorem line_at_zero (x v : E) :
    HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)

theorem Realizes.second_eq (q : Realizes f G θ L) (x v : E) :
    ⟪v,f.J x v⟫_ℝ = -second G (θ + L x) (L v) := by
  have h := line_at_zero x v
  have hf := ((show HasFDerivAt f.F (f.J x) ((fun t : ℝ => x + t • v) 0) by
    simpa using f.dF x).comp_hasDerivAt 0 h)
  have hd := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt 0 hf
  have h' : HasDerivAt (fun t : ℝ => ⟪v,f.F (x + t • v)⟫_ℝ) ⟪v,f.J x v⟫_ℝ 0 := hd
  simp_rw [q.force,map_add,map_smul,← add_assoc] at h'
  exact h'.unique (first_deriv G (θ + L x) (L v)).neg

theorem Realizes.third_eq (q : Realizes f G θ L) (e v : E) :
    ⟪v,f.H 0 e v⟫_ℝ = -third G θ (L e) (L v) := by
  let g : (E →L[ℝ] E) →L[ℝ] ℝ :=
    (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ E v)
  have h : HasDerivAt (fun t : ℝ => t • e) e 0 := by simpa using line_at_zero (0:E) e
  have hj := (show HasFDerivAt f.J (f.H 0) ((fun t : ℝ => t • e) 0) by
    simpa using f.dJ 0).comp_hasDerivAt 0 h
  have ht : HasDerivAt (fun t : ℝ => ⟪v,f.J (t • e) v⟫_ℝ) ⟪v,f.H 0 e v⟫_ℝ 0 :=
    g.hasFDerivAt.comp_hasDerivAt 0 hj
  simp_rw [q.second_eq, map_smul] at ht
  exact ht.unique (second_deriv G θ (L e) (L v)).neg

theorem Realizes.nonpos (q : Realizes f G θ L)
    (hpos : ∀ v, 0 ≤ second G θ v) (v : E) : ⟪v,f.J 0 v⟫_ℝ ≤ 0 := by
  rw [q.second_eq, map_zero, add_zero]
  exact neg_nonpos.mpr (hpos _)

theorem Realizes.stationary (q : Realizes f G θ L)
    (hstat : ∀ i, torque G θ i = 0) : f.F 0 = 0 := by
  have h := q.force 0 (f.F 0)
  rw [map_zero,add_zero,first_eq_zero_of_torque hstat,neg_zero] at h
  exact inner_self_eq_zero.mp h

theorem Realizes.kernel_test (q : Realizes f G θ L) (hc : G.Connected)
    (hsq : Square θ) (hstat : ∀ i, torque G θ i = 0)
    (hpos : ∀ v, 0 ≤ second G θ v) : f.KernelTest := by
  intro e he hker
  have hne : e ≠ 0 := norm_pos_iff.mp (by rw [he]; norm_num)
  have h := q.second_eq 0 e
  rw [hker,inner_zero_right,map_zero,add_zero] at h
  have hz : second G θ (L e) = 0 := by linarith
  obtain ⟨v,hs,hv,ht⟩ := negative_in_kernel hc hsq (first_eq_zero_of_torque hstat) hpos hz
    (q.nonconstant hne)
  obtain ⟨u,rfl⟩ := q.onto v hs
  refine ⟨u,nonpos_form_kernel _ (f.symm _) (q.nonpos hpos) ?_,?_⟩
  · rw [q.second_eq,map_zero,add_zero,hv,neg_zero]
  · rw [q.third_eq]
    exact neg_pos.mpr ht

theorem Realizes.kernel_basin_null [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    (q : Realizes f G θ L) (hc : G.Connected) (hsq : Square θ)
    (hstat : ∀ i, torque G θ i = 0) (hpos : ∀ v, 0 ≤ second G θ v)
    (hp : NullPullbacks μ f.φ) : μ (secantBasin f.φ f.KernelDirs) = 0 :=
  f.kernel_basin_null μ hp (q.nonpos hpos) (q.kernel_test hc hsq hstat hpos)

#print axioms Realizes.kernel_basin_null
end Dynamics.Quarter
