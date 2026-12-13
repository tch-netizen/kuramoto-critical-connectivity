import RootStrayCompatibility
import StrayMultiplierPerturbation

open scoped BigOperators
namespace KuramotoCore.QuarterKernel.RootStrayCompatibility
open OrderedMass

theorem robust_row_from_slacks (μ E O a b δ A B u v : ℝ)
    (hE : 0<E ∧ E≤1) (hO : 0<O ∧ O≤1)
    (ha : (1/4:ℝ)≤a ∧ a≤1) (hb : (1/4:ℝ)≤b ∧ b≤1)
    (hf : (1/100000:ℝ)≤4*b*O*(μ-E-O)-(a+b)*E^2)
    (hg : (1/100000:ℝ)≤4*a*E*(μ-E-O)-(a+b)*O^2)
    (hδ : 0≤δ) (hδmax : δ≤1/6000000)
    (hu : 0≤u) (hv : 0≤v) (huA : u≤A) (hvB : v≤B)
    (hcapA : A+u≤2*(E+δ)) (hcapB : B+v≤2*(O+δ))
    (hdegree : μ-δ≤A+B) :
    a*u^2*(u^2+v^2-A^2)+b*v^2*(u^2+v^2-B^2)≤-(1/800000:ℝ)*u^2*v^2 := by
  have ha0 : 0≤a := le_trans (by norm_num) ha.1
  have hb0 : 0≤b := le_trans (by norm_num) hb.1
  have hk0 : 0≤(a+b)*E^2 := mul_nonneg (add_nonneg ha0 hb0) (sq_nonneg E)
  have hp : 0<4*b*O := by
    have hbpos : 0<b := lt_of_lt_of_le (by norm_num) hb.1
    exact mul_pos (mul_pos (by norm_num) hbpos) hO.1
  have hd : 0<μ-E-O := by
    have hprod : 0<4*b*O*(μ-E-O) := by linarith only [hf,hk0]
    exact (mul_pos_iff_of_pos_left hp).mp hprod
  have hbo : b*O≤1 := by
    have hh := mul_le_mul hb.2 hO.2 hO.1.le (by norm_num : (0:ℝ)≤1)
    simpa only [one_mul] using hh
  have hbound := mul_le_mul_of_nonneg_right hbo hd.le
  have hdquant : (1/400000:ℝ)≤μ-E-O := by nlinarith only [hf,hk0,hbound]
  have hdshift : 0<μ-δ-(E+δ)-(O+δ) := by linarith only [hdquant,hδmax]
  have hc := Round12.IdealStar.compatible_weights_under_additive_loss μ E O a b
    (1/100000) δ ⟨hE.1.le,hE.2⟩ ⟨hO.1.le,hO.2⟩ ⟨ha0,ha.2⟩ ⟨hb0,hb.2⟩ hd.le
    (by norm_num) ⟨hδ,by linarith only [hδmax]⟩ (by norm_num; exact hδmax) hf hg
  have hc0 : (a+b+(1/800000:ℝ))*(E+δ)^2≤
      4*b*(O+δ)*(μ-δ-(E+δ)-(O+δ)) := by norm_num at hc; exact hc.1
  have hc1 : (a+b+(1/800000:ℝ))*(O+δ)^2≤
      4*a*(E+δ)*(μ-δ-(E+δ)-(O+δ)) := by norm_num at hc; exact hc.2
  exact Round12.IdealStar.mixed_row_weight_interval (μ-δ) (E+δ) (O+δ) A B u v a b
    (1/800000) (by linarith only [hE.1,hδ]) (by linarith only [hO.1,hδ]) hdshift
    ha0 hb0 (by norm_num) hu hv huA hvB hcapA hcapB hdegree hc0 hc1

/-- One parent-dependent pair of response weights controls every row at once,
including boundary-coordinate rows, after a uniform additive loss. -/
theorem global_robust_rows (X : Fin 4→ℝ) (F : ℝ)
    (hX : ∀i,0<X i) (hs : (∑i,X i)=1)
    (hF : ∀i,X i*(S7Explicit.mu0-X i)/2≤F ∧ F≤X i*X (i+1)) :
    ∃ (k : Fin 4) (b : Bool) (s : Fin 3) (r : Fin 4→ℝ),
      (∀i,0≤r i) ∧ (∑i,r i)=1 ∧ mass s r=(fun i => X (dihedralIndex k b i)) ∧
      ((1/4:ℝ)≤cosWeight s r ∧ cosWeight s r≤1) ∧
      ((1/4:ℝ)≤sinWeight s r ∧ sinWeight s r≤1) ∧
      ∀ (δ A B u v : ℝ),0≤δ→δ≤1/6000000→0≤u→0≤v→u≤A→v≤B→
        A+u≤2*(mass s r 0+δ)→B+v≤2*(mass s r 1+δ)→S7Explicit.mu0-δ≤A+B→
        cosWeight s r*u^2*(u^2+v^2-A^2)+sinWeight s r*v^2*(u^2+v^2-B^2)
          ≤-(1/800000:ℝ)*u^2*v^2 := by
  obtain ⟨k,b,s,r,hr,hrs,hrep,_hmax,_h13,ha,hb,hf,hg⟩ := global_compatibility X F hX hs hF
  have hXi : ∀i,X i≤1 := by
    intro i
    have hh : X i≤∑j,X j := Finset.single_le_sum (fun j _ => (hX j).le) (Finset.mem_univ i)
    rwa [hs] at hh
  have hE : 0<mass s r 0 ∧ mass s r 0≤1 := by rw [hrep];exact ⟨hX _,hXi _⟩
  have hO : 0<mass s r 1 ∧ mass s r 1≤1 := by rw [hrep];exact ⟨hX _,hXi _⟩
  refine ⟨k,b,s,r,hr,hrs,hrep,ha,hb,?_⟩
  intro δ A B u v hδ hδmax hu hv huA hvB hcapA hcapB hdegree
  exact robust_row_from_slacks S7Explicit.mu0 (mass s r 0) (mass s r 1)
    (cosWeight s r) (sinWeight s r) δ A B u v hE hO ha hb hf hg hδ hδmax
    hu hv huA hvB hcapA hcapB hdegree

end KuramotoCore.QuarterKernel.RootStrayCompatibility
#print axioms KuramotoCore.QuarterKernel.RootStrayCompatibility.robust_row_from_slacks
#print axioms KuramotoCore.QuarterKernel.RootStrayCompatibility.global_robust_rows
