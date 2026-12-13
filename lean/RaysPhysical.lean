import RaysPressure

noncomputable section
namespace KuramotoCore.Round12.Rays
open SectorTrial hiding E
open Current Hull Arc.Digits

def Signs (p : Raw) :=
  ∀(g : Bool) (i j : Side),slot8 i≤slot8 j →
    ∀x y : ℝ,0≤x → x≤20711/50000 → 0≤y → y≤20711/50000 →
      0≤E.val x y (form p g i j)

theorem nonneg (p : Raw) (hg : p.sheet.G.IsHermitian) (hq : p.sheet.Q.IsHermitian)
    (hp : p.sheet.P.IsHermitian) (hs : Signs p) (g : Bool)
    (a d : Ray) (ha : a.inside) (hd : d.inside) : 0≤target p g a d := by
  let i : Side := (a.k,a.neg)
  let j : Side := (d.k,d.neg)
  rcases le_total (slot8 i) (slot8 j) with h|h
  · have hu := hs g i j h _ _ ha.1 ha.2 hd.1 hd.2
    rw [ev_form p i j hg g (rho_pos ha.1 ha.2) (rho_pos hd.1 hd.2)] at hu
    exact nonneg_of_mul_nonneg_right hu
      (mul_pos (mul_pos (by norm_num) (fullB_pos ha.1 ha.2)) (fullB_pos hd.1 hd.2))
  · have hu := hs g j i h _ _ hd.1 hd.2 ha.1 ha.2
    rw [ev_form p j i hg g (rho_pos hd.1 hd.2) (rho_pos ha.1 ha.2)] at hu
    rw [target_symm p hq hp g a d]
    exact nonneg_of_mul_nonneg_right hu
      (mul_pos (mul_pos (by norm_num) (fullB_pos hd.1 hd.2)) (fullB_pos ha.1 ha.2))

def EntryChecks (p : Raw) :=
  (∀i j,p.Q i j=p.Q j i) ∧ (∀i j,p.P i j=p.P j i) ∧
    (∀i,0≤p.a i) ∧ ∀i j,0≤p.W i j 0

instance (p : Raw) : Decidable (EntryChecks p) := by unfold EntryChecks; infer_instance

theorem symmetric {n : ℕ} {A : Fin n → Fin n → ℤ} (h : ∀i j,A i j=A j i) :
    (castEntries A).IsHermitian := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.conjTranspose_apply,star_trivial,castEntries]
  exact congrArg (fun z : ℤ=>(z:ℝ)) (h j i)

theorem rational_tests (p : Raw) (he : EntryChecks p) (hg : p.sheet.G.PosSemidef)
    (hm : (inject.conjTranspose * (p.sheet.Q*inject)).PosSemidef) (hs : Signs p) :
    p.sheet.RationalTests := by
  obtain ⟨hq,hp,ha,hw⟩ := he
  refine ⟨hg,hm,?_,fun k=>Int.cast_nonneg.mpr (ha k),
    fun i j=>Int.cast_nonneg.mpr (hw i j),?_⟩
  · change 0≤(p.c:ℝ)/100000000
    positivity
  intro a d hu hv
  have h := nonneg p hg.isHermitian (symmetric hq) (symmetric hp) hs
  exact ⟨h false a d hu hv,sub_nonneg.mp (h true a d hu hv)⟩

end KuramotoCore.Round12.Rays
end

#print axioms KuramotoCore.Round12.Rays.rational_tests
