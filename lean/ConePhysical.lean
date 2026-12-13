import ConeBalance

noncomputable section
namespace KuramotoCore.Round12.Cone
open Hull Quartic PhysicalDual Real

variable {n : ℕ}

theorem physical (hn : 0<n) (G : Graph n) {θ : Phase n} (h : IsLocalMinimum G θ)
    (p : Cert) (hp : p.Valid)
    (hd : (p.mu:ℝ)/10000*(n:ℝ)≤(minimumDegree G:ℝ)+1) :
    2*((p.mu:ℝ)/10000)*av (fun i=>poly p.W (θ i)) ≤
      av (fun i=>av (fun j=>p.P (θ i) (θ j))) := by
  classical
  have hm (i : Fin n) : (p.mu:ℝ)/10000*(n:ℝ)≤(G.degree i:ℝ)+1 := by
    have hh : minimumDegree G≤G.degree i := G.minDegree_le_degree i
    exact hd.trans (add_le_add_right (by exact_mod_cast hh : (minimumDegree G:ℝ)≤(G.degree i:ℝ)) 1)
  obtain ⟨F,hF⟩ := gram_form hp.hL
  let V := fun k : Fin 10 => fun i => F.mulVec (c5 (θ i)) k
  let a := fun i => poly p.W (θ i)
  let b := fun i => poly p.F (θ i)
  have hk (i j : Fin n) : kernel θ a b V i j ≤ p.P (θ i) (θ j) := by
    apply le_trans _ (hp.paid _ _)
    unfold kernel Cert.K a b V
    rw [hF,← Finset.mul_sum,mul_comm (sin (θ i-θ j))]
  have hh := localMinimum_dual_envelope G h a b V ((p.mu:ℝ)/10000*(n:ℝ))
    (fun i=>hp.degree _) hm (fun i j=>p.P (θ i) (θ j)) (fun i j=>hp.major _ _) hk
  change 2*((p.mu:ℝ)/10000)*av a ≤ _
  simp only [av,← Finset.sum_div]
  convert div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hh (Nat.cast_nonneg n))
    (Nat.cast_nonneg n) using 1
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  field_simp
  ring

theorem mean_W (θ : Phase n) (p : Cert) :
    av (fun i=>poly p.W (θ i))=side p.W (moments θ) := by
  simp only [poly,side,moments,dotProduct,mean_sum,av_mul']

theorem mean_P (θ : Phase n) (p : Cert) :
    av (fun i=>av (fun j=>p.P (θ i) (θ j)))=quad (moments θ) (castEntries p.D) := by
  have hh (i : Fin n) : av (fun j=>p.P (θ i) (θ j)) =
      dotProduct ((castEntries p.D).mulVec (moments θ)) (b7 (θ i)) := by
    rw [dotProduct_comm]
    unfold Cert.P
    rw [mean_dot]
    apply congrArg (dotProduct (b7 (θ i)))
    funext k
    exact mean_dot (castEntries p.D k) (fun j=>b7 (θ j))
  simp_rw [hh]
  rw [mean_dot,dotProduct_comm]
  rfl

theorem exclude (hn : 0<n) (G : Graph n) {θ : Phase n} (h : IsLocalMinimum G θ)
    (p : Cert) (hp : p.Valid)
    (hd : (p.mu:ℝ)/10000*(n:ℝ)≤(minimumDegree G:ℝ)+1)
    (hs : moments θ 8=0) (hz : ∀a,0≤side (p.Z a) (moments θ)) : False := by
  have hlo := physical hn G h p hp hd
  rw [mean_W,mean_P] at hlo
  have h0 : moments θ 0=1 := av_const hn 1
  exact (not_le_of_gt (strict_price _ p hp h0 hs hz)) hlo

end KuramotoCore.Round12.Cone
end

#print axioms KuramotoCore.Round12.Cone.exclude
