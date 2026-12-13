import QuarterHardResponse
import Mathlib.Algebra.QuadraticDiscriminant

open scoped BigOperators

namespace KuramotoCore.QuarterKernel

theorem dirichlet_diagonal_expansion {n : ℕ} (K : Fin n → Fin n → ℝ)
    (hK : ∀ i j,K j i=K i j) (w : Fin n → ℝ) :
    weightedDirichlet K w=(∑ i,(∑ j,K i j)*(w i)^2)-
      ∑ i,∑ j,K i j*w i*w j := by
  rw [weightedDirichlet_eq_laplacian K hK]
  unfold weightedLaplacian
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  simp only [mul_sub,Finset.mul_sum,Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _hi
    ring
  · apply Finset.sum_congr rfl
    intro i _hi
    apply Finset.sum_congr rfl
    intro j _hj
    ring

theorem dirichlet_affine_expansion {n : ℕ} (K : Fin n → Fin n → ℝ)
    (hK : ∀ i j,K j i=K i j) (v w : Fin n → ℝ) :
    weightedDirichlet K (fun i=>v i+w i)=weightedDirichlet K v+
      2*(∑ i,w i*weightedLaplacian K v i)+weightedDirichlet K w := by
  have hsk : ∀ i j,K j i*(v j-v i)= -(K i j*(v i-v j)) := by
    intro i j
    rw [hK]
    ring
  have hc := skew_difference_sum (fun i j=>K i j*(v i-v j)) hsk w
  have he : weightedDirichlet K (fun i=>v i+w i)=weightedDirichlet K v+
      (∑ i,∑ j,K i j*(v i-v j)*(w i-w j))+weightedDirichlet K w := by
    unfold weightedDirichlet
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _hi
    apply Finset.sum_congr rfl
    intro j _hj
    ring
  rw [he]
  change _=weightedDirichlet K v+2*(∑ i,w i*(∑ j,K i j*(v i-v j)))+weightedDirichlet K w
  linarith only [hc]

theorem bounded_cross_term (k x y : ℝ) (hk : |k|≤1) :
    -(k*x*y)≤((x^2+y^2)/2) := by
  have ha : |k*x*y|≤|x| * |y| := by
    rw [abs_mul,abs_mul]
    nlinarith only [hk,abs_nonneg x,abs_nonneg y,
      mul_nonneg (sub_nonneg.mpr hk) (mul_nonneg (abs_nonneg x) (abs_nonneg y))]
  have hb := sq_nonneg (|x| - |y|)
  have hx : |x|^2=x^2 := sq_abs x
  have hy : |y|^2=y^2 := sq_abs y
  nlinarith only [ha,hb,hx,hy,neg_le_abs (k*x*y)]

theorem supported_dirichlet_diagonal_upper {n : ℕ} (K : Fin n → Fin n → ℝ)
    (hK : ∀ i j,K j i=K i j) (habs : ∀ i j,|K i j|≤1)
    (S : Finset (Fin n)) (w : Fin n → ℝ) (hw : ∀ i,i∉S→w i=0) :
    weightedDirichlet K w≤∑ i∈S,((∑ j,K i j)+(S.card : ℝ))*(w i)^2 := by
  classical
  have hdiag : (∑ i,(∑ j,K i j)*(w i)^2)=∑ i∈S,(∑ j,K i j)*(w i)^2 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro i _hi hi
    rw [hw i hi]
    ring
  have hcross : (∑ i,∑ j,K i j*w i*w j)=∑ i∈S,∑ j∈S,K i j*w i*w j := by
    calc
      _ = ∑ i∈S,∑ j,K i j*w i*w j := by
        symm
        apply Finset.sum_subset (Finset.subset_univ S)
        intro i _hi hi
        simp only [hw i hi,mul_zero,zero_mul,Finset.sum_const_zero]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _hi
        symm
        apply Finset.sum_subset (Finset.subset_univ S)
        intro j _hj hj
        rw [hw j hj,mul_zero]
  have hb : -(∑ i∈S,∑ j∈S,K i j*w i*w j)≤(S.card : ℝ)*(∑ i∈S,(w i)^2) := by
    calc
      _ = ∑ i∈S,∑ j∈S,-(K i j*w i*w j) := by simp only [Finset.sum_neg_distrib]
      _ ≤ ∑ i∈S,∑ j∈S,((w i)^2+(w j)^2)/2 := by
        apply Finset.sum_le_sum
        intro i _hi
        apply Finset.sum_le_sum
        intro j _hj
        exact bounded_cross_term _ _ _ (habs i j)
      _ = _ := by
        simp only [add_div,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
          Finset.mul_sum,Finset.sum_div]
        ring_nf
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _hi
        ring
  rw [dirichlet_diagonal_expansion K hK,hdiag,hcross]
  simp only [add_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  linarith only [hb]

theorem finite_stray_schur {n : ℕ} (K : Fin n → Fin n → ℝ)
    (hK : ∀ i j,K j i=K i j) (habs : ∀ i j,|K i j|≤1)
    (hPSD : ∀ w : Fin n → ℝ,0≤weightedDirichlet K w)
    (S : Finset (Fin n)) (hS : S.Nonempty)
    (hfield : ∀ i∈S,0≤∑ j,K i j) (v : Fin n → ℝ) :
    (∑ i∈S,(weightedLaplacian K v i)^2/((∑ j,K i j)+(S.card : ℝ)))≤weightedDirichlet K v := by
  classical
  let D := fun i=>(∑ j,K i j)+(S.card : ℝ)
  let L := weightedLaplacian K v
  let w := fun i=>if i∈S then -L i/D i else 0
  have hD : ∀ i∈S,0<D i := by
    intro i hi
    have hc : (0 : ℝ)<S.card := by exact_mod_cast Finset.card_pos.mpr hS
    exact add_pos_of_nonneg_of_pos (hfield i hi) hc
  have hp := hPSD (fun i=>v i+w i)
  rw [dirichlet_affine_expansion K hK] at hp
  have hu := supported_dirichlet_diagonal_upper K hK habs S w (fun i hi=>by simp [w,hi])
  have hc : (∑ i,w i*weightedLaplacian K v i)= -(∑ i∈S,(L i)^2/D i) := by
    simp only [w,ite_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _hi
    dsimp only [L]
    ring
  have hd : (∑ i∈S,((∑ j,K i j)+(S.card : ℝ))*(w i)^2)=∑ i∈S,(L i)^2/D i := by
    apply Finset.sum_congr rfl
    intro i hi
    change D i*(w i)^2=(L i)^2/D i
    simp only [w,if_pos hi]
    field_simp [ne_of_gt (hD i hi)]
    ring
  rw [hc] at hp
  rw [hd] at hu
  change (∑ i∈S,(L i)^2/D i)≤weightedDirichlet K v
  linarith only [hp,hu]

end KuramotoCore.QuarterKernel

#print axioms KuramotoCore.QuarterKernel.finite_stray_schur
