import QuarterFiniteMeanControl

open scoped BigOperators

namespace KuramotoCore.QuarterRepair

open Round12.TinyTrial

noncomputable def repairedDegree {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4)
    (V : (l : Fin 4) → retainedQuarterVertices B j l → retainedQuarterVertices B j (l+1) → ℝ)
    (l : Fin 4) (a : retainedQuarterVertices B j l) : ℝ := ∑ b,V l a b

theorem repaired_degree_bounds {n : ℕ} (G : Graph n) (B : Finset (Fin n)) (j : Fin n → Fin 4)
    (ε : ℝ) (hsmall : ε≤1/96000)
    (hsize : ∀ l,(n : ℝ)/16≤((group B j l).card : ℝ))
    (hdensity : ∀ a∈B,(5/8 : ℝ)*((group B j (j a+1)).card : ℝ)≤mainWeight G B j a (j a+1))
    (V : (l : Fin 4) → retainedQuarterVertices B j l → retainedQuarterVertices B j (l+1) → ℝ)
    (hV : ∀ l a b,V l a b≤edge G a.val b.val)
    (hretain : ∀ l a b,(1-48000*ε)*edge G a.val b.val≤V l a b) :
    ∀ l a,(n : ℝ)/64≤repairedDegree B j V l a ∧ repairedDegree B j V l a≤n := by
  intro l a
  have ha := Finset.mem_filter.mp a.property
  have hd := hdensity a.val ha.1
  rw [ha.2] at hd
  have hret : (1-48000*ε)*mainWeight G B j a.val (l+1)≤repairedDegree B j V l a := by
    rw [← retainedQuarter_sum G B j a.val (l+1),Finset.mul_sum]
    exact Finset.sum_le_sum (fun b _ => hretain l a b)
  have hhalf : 1/2≤1-48000*ε := by linarith only [hsmall]
  have hmul := mul_le_mul_of_nonneg_right hhalf (mainWeight_nonneg G B j a.val (l+1))
  have hu : repairedDegree B j V l a≤mainWeight G B j a.val (l+1) := by
    rw [← retainedQuarter_sum G B j a.val (l+1)]
    exact Finset.sum_le_sum (fun b _ => hV l a b)
  have hcap := mainWeight_le_group_card G B j a.val (l+1)
  have hc : ((group B j (l+1)).card : ℝ)≤n := by
    exact_mod_cast (show (group B j (l+1)).card≤n by simpa using Finset.card_le_univ (group B j (l+1)))
  constructor
  · nlinarith only [hret,hmul,hd,hsize (l+1),(Nat.cast_nonneg n : (0 : ℝ)≤n)]
  · exact hu.trans (hcap.trans hc)

theorem repaired_common_mass_lower {n : ℕ} (B : Finset (Fin n)) (j : Fin n → Fin 4)
    (V : (l : Fin 4) → retainedQuarterVertices B j l → retainedQuarterVertices B j (l+1) → ℝ)
    (F : ℝ) (hs : ∀ l,(∑ a,repairedDegree B j V l a)=F)
    (hsize : ∀ l,(n : ℝ)/16≤((group B j l).card : ℝ))
    (hdegree : ∀ l a,(n : ℝ)/64≤repairedDegree B j V l a) :
    (n : ℝ)^2/1024≤F := by
  have hsum : (∑ _a : retainedQuarterVertices B j 0,(n : ℝ)/64)≤F := by
    rw [← hs 0]
    exact Finset.sum_le_sum (fun a _ => hdegree 0 a)
  have hcard : Fintype.card (retainedQuarterVertices B j 0)=(group B j 0).card := Fintype.card_coe _
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard] at hsum
  have hm := mul_le_mul_of_nonneg_right (hsize 0) (show (0 : ℝ)≤(n : ℝ)/64 by positivity)
  nlinarith only [hsum,hm]

theorem finite_profile_error_absorption (N V U F ε A : ℝ)
    (hN : 0<N) (hV : 0≤V) (hU : U^2≤N*V)
    (hε : 0≤ε) (hsmall : ε≤1/1000000000)
    (hF : N^2/1024≤F)
    (hA : (N/64)*((1-4*ε)*V)-4*(960160*ε*N*U)^2/F≤A) :
    N*V/128≤A := by
  have hFp : 0<F := lt_of_lt_of_le (by positivity : (0 : ℝ)<N^2/1024) hF
  have he2 : ε^2≤(1/1000000000 : ℝ)^2 := pow_le_pow_left₀ hε hsmall 2
  have hcoef : (960160 : ℝ)^2*ε^2≤1/1048576 := by nlinarith only [he2]
  have hprod1 := mul_le_mul_of_nonneg_left hU (show 0≤(960160 : ℝ)^2*ε^2*N^2 by positivity)
  have hprod2 := mul_le_mul_of_nonneg_right hcoef (show 0≤N^3*V by positivity)
  have hEsq : (960160*ε*N*U)^2≤N^3*V/1048576 := by
    nlinarith only [hprod1,hprod2]
  have hprodF := mul_le_mul_of_nonneg_right hF (show 0≤N*V/256 by positivity)
  have herr : 4*(960160*ε*N*U)^2/F≤N*V/256 := by
    apply (div_le_iff₀ hFp).mpr
    nlinarith only [hEsq,hprodF]
  have hquarter : 3/4≤1-4*ε := by linarith only [hsmall]
  have hbase := mul_le_mul_of_nonneg_right hquarter (show 0≤N*V/64 by positivity)
  nlinarith only [hA,herr,hbase]

end KuramotoCore.QuarterRepair

#print axioms KuramotoCore.QuarterRepair.repaired_degree_bounds
#print axioms KuramotoCore.QuarterRepair.finite_profile_error_absorption
