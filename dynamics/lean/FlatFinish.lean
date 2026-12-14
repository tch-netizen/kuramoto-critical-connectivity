import FlatRecheck

/-!
The endpoint uses only the open condition D > 0. The square case D = 0
is the conclusion of the transfer, so a uniform lower bound on D would
be unnecessary. Both exact atlases are used with their original data.
-/

open KuramotoCore KuramotoCore.Round12 Real
namespace Dynamics.Quarter

private theorem eight_trials {D x y z : ℝ} (hs : 5/1000 ≤ D) (hu : D ≤ 1/10)
    (h : SectorTrial.Eight D x y z) :
    ∃ m d b : ℕ, SectorTrial.Represents m d b (6929/10000) D (Current.boxes x y z) := by
  rcases h with h|h|h|h|h|h|h|h
  · exact Rays.covers_atlas 0 D x y z hs hu h
  · exact Rays.covers_atlas 1 D x y z hs hu h
  · exact Rays.covers_atlas 2 D x y z hs hu h
  · exact Rays.covers_atlas 3 D x y z hs hu h
  · exact Rays.covers_atlas 4 D x y z hs hu h
  · exact Rays.covers_atlas 5 D x y z hs hu h
  · exact Rays.covers_atlas 6 D x y z hs hu h
  · exact Rays.covers_atlas 7 D x y z hs hu h

private theorem no_residual {n : ℕ} (hn : 0 < n) (G : Graph n)
    (hd : S7Explicit.mu0*(n:ℝ) ≤ (minimumDegree G:ℝ)+1)
    {D x y z : ℝ} (hr : Flat.Round12.Current.Residual G D x y z) : False := by
  have hD : 0 < D := hr.1
  rcases le_total D (5/1000) with hu|hu
  · obtain ⟨i,w,hw,hs,hb⟩ := Flat.Round12.SmallArc.small_weights hr hu
    obtain ⟨θ,j,hl,_,hR,h0,hj,hm⟩ := hr.2.2.1.1
    rw [←hm] at hb
    exact Flat.Round12.SmallArc.all_excluded i hn G hd θ j hl hj h0 D hD hu hR w hw hs hb
  have hm : (6929/10000:ℝ) ≤ S7Explicit.mu0 := by linarith only [S7Explicit.mu0_bounds.1]
  have hm' : S7Explicit.mu0 ≤ 6930/10000 := by linarith only [S7Explicit.mu0_bounds.2]
  have h := Flat.Round12.Current.Region.refined hr.2.2.1 hn hd hm hm' Current.hard_valid
    hD.le hr.2.1.le hr.2.2.2
  have hc := SectorTrial.cells_of_refined hD.le hr.2.2.2 h
  obtain ⟨m,d,b,ht⟩ := eight_trials hu hr.2.1.le (SectorTrial.eight_of_cells hD.le hc)
  exact Flat.Round12.SectorTrial.Represents.excludes ht hn G
    ((mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg n)).trans hd) hD hr.2.2.1.1

theorem flatTransfer_mu0 : FlatTransfer KuramotoCore.S7Explicit.mu0 := by
  intro n hn₂ G hd θ hz hpos
  by_contra hnsq
  have hl := Inputs.of_stationary hz hpos hnsq
  have hns : ¬ Synchronous θ := by
    intro hs
    apply Inputs.not_fourfold_synchronous hl
    intro i j
    obtain ⟨k,hk⟩ := hs i j
    refine ⟨4*k, ?_⟩
    push_cast
    rw [←mul_sub, hk]
    ring
  have hn : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm : (6929/10000:ℝ) ≤ S7Explicit.mu0 := by linarith only [S7Explicit.mu0_bounds.1]
  have hm' : S7Explicit.mu0 ≤ 6930/10000 := by linarith only [S7Explicit.mu0_bounds.2]
  change S7Explicit.mu0*(n:ℝ) ≤ (minimumDegree G:ℝ)+1 at hd
  have hd' := (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg n)).trans hd
  have hv := Flat.Round12.Quartic.closed_fourth_lower90 hn G hl hns hd'
  have h₁ := Flat.Round12.orderNormSq_cap6929 hn G hd' hl hns
  have hu : sqrt (orderNormSq (fun i => 4*θ i)) < (n:ℝ) := by
    apply (Real.sqrt_lt (orderNormSq_nonneg _) hn'.le).mpr
    refine (orderNormSq_le_card_sq _).lt_of_ne ?_
    intro he
    exact Inputs.not_fourfold_synchronous hl ((orderNormSq_eq_card_sq_iff _).mp he)
  let R := sqrt (orderNormSq (fun i => 4*θ i))/(n:ℝ)
  have hr : 9/10 < R := (lt_div_iff₀ hn').mpr hv
  have hr' : R < 1 := (div_lt_iff₀ hn').mpr (by rw [one_mul]; exact hu)
  have he : sqrt (orderNormSq (fun i => 4*θ i)) = R*(n:ℝ) := (div_mul_cancel₀ _ hn'.ne').symm
  obtain ⟨x,y,z,hw⟩ := Flat.Round12.Current.region_of_minimum hn G hl hns hd hm hm' he hr.le h₁
    Current.hard_valid
  obtain ⟨u,v,w,hh,hq⟩ := Flat.Round12.Current.Region.orient hw hn hm hd hr.le hr'.le
  apply no_residual hn G hd (D:=1-R) (x:=u) (y:=v) (z:=w)
  refine ⟨?_,by linarith only [hr],?_,hq⟩
  · exact sub_pos.mpr hr'
  · rwa [sub_sub_cancel]

#print axioms flatTransfer_mu0
end Dynamics.Quarter
