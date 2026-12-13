import RaySignWalk

namespace KuramotoCore.Round12.RaySign
open Finset

open Arc.Digits

private theorem channel (l : Monos)
    (hx : ev l B 1 < B^25) (hy : ev l 1 B < B^25) :
    ∃ a : Mat, mass a=l.length ∧ word a=ev l B (B^25) ∧
      ∀ X Y : ℝ,dot a (hm X 1 Y 1)=ev l X Y := by
  induction l with
  | nil =>
    refine ⟨fun _=>0,?_⟩
    simp [mass,word,ev,dot]
  | cons p l ih =>
    have hp : B^p.1 + ev l B 1 < B^25 := by
      simpa only [ev,List.map_cons,List.sum_cons,one_pow,mul_one] using hx
    have hq : B^p.2 + ev l 1 B < B^25 := by
      simpa only [ev,List.map_cons,List.sum_cons,one_pow,one_mul] using hy
    have h₁ : p.1<25 := by
      by_contra! h
      exact (not_lt_of_ge (Nat.pow_le_pow_right B_pos h)) (lt_of_le_of_lt (Nat.le_add_right _ _) hp)
    have h₂ : p.2<25 := by
      by_contra! h
      exact (not_lt_of_ge (Nat.pow_le_pow_right B_pos h)) (lt_of_le_of_lt (Nat.le_add_right _ _) hq)
    obtain ⟨a,hmass,hw,he⟩ :=
      ih (lt_of_le_of_lt (Nat.le_add_left _ _) hp) (lt_of_le_of_lt (Nat.le_add_left _ _) hq)
    let i : Idx := (⟨p.1,h₁⟩,⟨p.2,h₂⟩)
    let b : Mat := fun j=>if i=j then 1 else 0
    refine ⟨fun j=>b j+a j,?_,?_,?_⟩
    · rw [List.length_cons,←hmass]
      simp only [mass,b,sum_add_distrib,sum_ite_eq,mem_univ,if_true,add_comm]
    · rw [word_add,hw]
      have hbi : word b=B^p.1*(B^25)^p.2 := by
        simp only [word,b,ite_mul,zero_mul,one_mul,sum_ite_eq,mem_univ,if_true,
          code_val,pow_add,pow_mul]
        rfl
      rw [hbi]
      rfl
    · intro X Y
      simp only [dot,Nat.cast_add,add_mul,sum_add_distrib,b,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
        ite_mul,zero_mul,one_mul,sum_ite_eq,mem_univ,if_true]
      change hm X 1 Y 1 i+dot a (hm X 1 Y 1)=_
      rw [he]
      simp only [hm,fac,one_pow,mul_one]
      rfl

/-- Kernel-checked, outward-rounded Bernstein subdivision over the full rational
ray square. The input uses the ordinary power basis in X and Y. -/
theorem sound {u : Cert} {e : E} (h : check u e)
    {X Y : ℝ} (hx : 0≤X) (hx' : X≤20711/50000) (hy : 0≤Y) (hy' : Y≤20711/50000) :
    0≤E.val X Y e := by
  obtain ⟨l,m,he,hv⟩ := E.represented e
  simp only [check,he,ev_len,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hl,hm'⟩,hl₁⟩,hm₁⟩,hl₂⟩,hm₂⟩,hh⟩ := h
  obtain ⟨a,h₁,hw,hx'₁⟩ := channel l hl₁ hl₂
  obtain ⟨b,h₂,hz,hx'₂⟩ := channel m hm₁ hm₂
  rw [←h₁] at hl
  rw [←h₂] at hm'
  rw [←hw,←hz,prep_word hl,prep_word hm'] at hh
  have ha (i : Idx) : prep false a i<B := lt_of_le_of_lt
    ((mass_le _ i).trans (prep_bound hl false)) (by decide +kernel)
  have hb (i : Idx) : prep true b i<B := lt_of_le_of_lt
    ((mass_le _ i).trans (prep_bound hm' true)) (by decide +kernel)
  rw [hv,sub_nonneg,←hx'₁,←hx'₂]
  exact accepts_start (walk_good ha hb hh) hx hx' hy hy'

#print axioms sound

end KuramotoCore.Round12.RaySign
