import ProjectiveMomentDefs
import ProjectiveScalarDomain

open scoped BigOperators

namespace KuramotoCore.Round12.ProjectiveMoments

/-- The thirteen projective domain inequalities, integrated from physical atoms. -/
theorem moment_domain {n : ℕ} (S : Finset (Fin n)) (w a : Phase n)
    (hw : ∀ i ∈ S, 0≤w i) (ha : ∀ i ∈ S, |a i|≤1)
    (hphys : ∀ i ∈ S, w i*Real.sqrt (1+(a i)^2)=1) :
    0≤moment S w a 0 ∧
    0≤moment S w a 0-moment S w a 2 ∧
    0≤moment S w a 2+moment S w a 3 ∧
    0≤moment S w a 2-moment S w a 3 ∧
    0≤moment S w a 4 ∧
    0≤moment S w a 2-moment S w a 4 ∧
    0≤loss S w a-(2/5)*moment S w a 2 ∧
    0≤moment S w a 2/2-loss S w a ∧
    0≤loss S w a-moment S w a 2/2+moment S w a 4/8 ∧
    0≤moment S w a 2/2-(2/25)*moment S w a 4-loss S w a ∧
    0≤rawSecond S a-moment S w a 2-(2/5)*moment S w a 4 ∧
    0≤moment S w a 2+moment S w a 4/2-rawSecond S a ∧
    0≤(10/7)*moment S w a 2-rawSecond S a := by
  have hs (i : Fin n) (hi : i ∈ S) := scalar_domain (hw i hi) (ha i hi) (hphys i hi)
  have h0 := Finset.sum_nonneg (fun i hi => (hs i hi).1)
  have h1 := Finset.sum_nonneg (fun i hi => (hs i hi).2.1)
  have h2 := Finset.sum_nonneg (fun i hi => (hs i hi).2.2.1)
  have h3 := Finset.sum_nonneg (fun i hi => (hs i hi).2.2.2.1)
  have h4 := Finset.sum_nonneg (fun i hi => (hs i hi).2.2.2.2.1)
  have h5 := Finset.sum_nonneg (fun i hi => (hs i hi).2.2.2.2.2.1)
  have h6 := Finset.sum_nonneg (fun i hi => (hs i hi).2.2.2.2.2.2.1)
  have h7 := Finset.sum_nonneg (fun i hi => (hs i hi).2.2.2.2.2.2.2.1)
  have h8 := Finset.sum_nonneg (fun i hi => (hs i hi).2.2.2.2.2.2.2.2.1)
  have h9 := Finset.sum_nonneg (fun i hi => (hs i hi).2.2.2.2.2.2.2.2.2.1)
  have h10 := Finset.sum_nonneg (fun i hi => (hs i hi).2.2.2.2.2.2.2.2.2.2.1)
  have h11 := Finset.sum_nonneg (fun i hi => (hs i hi).2.2.2.2.2.2.2.2.2.2.2.1)
  have h12 := Finset.sum_nonneg (fun i hi => (hs i hi).2.2.2.2.2.2.2.2.2.2.2.2)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  simpa only [moment, loss, rawSecond, pow_zero, mul_one] using
    And.intro h0 (And.intro h1 (And.intro h2 (And.intro h3 (And.intro h4
      (And.intro h5 (And.intro h6 (And.intro h7 (And.intro h8 (And.intro h9
        (And.intro h10 (And.intro h11 h12)))))))))))

theorem moment_cauchy {n : ℕ} (S : Finset (Fin n)) (w a : Phase n)
    (hw : ∀ i ∈ S, 0≤w i) (p q : ℕ) :
    (moment S w a (p+q))^2 ≤ moment S w a (p+p)*moment S w a (q+q) := by
  have h := weighted_cauchy S w (fun i => a i^p) (fun i => a i^q) hw
  simpa only [moment, pow_add, pow_two, mul_assoc] using h

/-- Four principal-minor inequalities of the Hankel and localizer matrices. -/
theorem moment_minors {n : ℕ} (S : Finset (Fin n)) (w a : Phase n)
    (hw : ∀ i ∈ S, 0≤w i) (ha : ∀ i ∈ S, |a i|≤1) :
    0≤moment S w a 0*moment S w a 2-(moment S w a 1)^2 ∧
    0≤moment S w a 0*moment S w a 4-(moment S w a 2)^2 ∧
    0≤moment S w a 2*moment S w a 4-(moment S w a 3)^2 ∧
    0≤(moment S w a 0-moment S w a 2)*(moment S w a 2-moment S w a 4)-
      (moment S w a 1-moment S w a 3)^2 := by
  have h1 := moment_cauchy S w a hw 0 1
  have h2 := moment_cauchy S w a hw 0 2
  have h3 := moment_cauchy S w a hw 1 2
  have h4 := moment_cauchy S (localizerWeight w a) a
    (localizerWeight_nonneg S w a hw ha) 0 1
  norm_num only [Nat.reduceAdd, localizer_moment] at h1 h2 h3 h4
  exact ⟨sub_nonneg.mpr h1,sub_nonneg.mpr h2,sub_nonneg.mpr h3,sub_nonneg.mpr h4⟩

end KuramotoCore.Round12.ProjectiveMoments

#print axioms KuramotoCore.Round12.ProjectiveMoments.moment_domain
#print axioms KuramotoCore.Round12.ProjectiveMoments.moment_minors
