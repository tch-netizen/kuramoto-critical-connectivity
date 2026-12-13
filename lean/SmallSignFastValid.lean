import SmallSignFastLink
import SmallSignFastScalar

namespace KuramotoCore.Round12.SmallSign
namespace Fast
open Finset
noncomputable section

def Valid (a : Blk) (f : ℝ→ℝ) : Prop :=
  a.ok → ∃ p n : Band, Link a p n ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 → p.ev x-n.ev x=f x

variable {a b : Blk} {f g : ℝ→ℝ}

theorem Valid.congr (ha : Valid a f) (h : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → f x=g x) :
    Valid a g := by
  intro h'
  obtain ⟨p,n,hp,he⟩ := ha h'
  exact ⟨p,n,hp,fun x hx hx'=>(he x hx hx').trans (h x hx hx')⟩

theorem Valid.neg (ha : Valid a f) : Valid a.neg (fun x=>-f x) := by
  intro h
  obtain ⟨p,n,hp,he⟩ := ha h
  exact ⟨n,p,hp.neg,fun x hx hx'=>by dsimp only; rw [←he x hx hx']; ring⟩

theorem Valid.add (ha : Valid a f) (hb : Valid b g) : Valid (a.add b) (fun x=>f x+g x) := by
  intro h
  simp only [Blk.add,Bool.and_eq_true] at h
  obtain ⟨p,n,hp,he⟩ := ha h.1
  obtain ⟨q,m,hq,he'⟩ := hb h.2
  refine ⟨p.add q,n.add m,hp.add hq,?_⟩
  intro x hx hx'
  dsimp only
  rw [←he x hx hx',←he' x hx hx',Band.add_ev,Band.add_ev]
  ring

theorem Valid.mul (ha : Valid a f) (hb : Valid b g) : Valid (a.mul b) (fun x=>f x*g x) := by
  intro h
  simp only [Blk.mul,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨p,n,hp,he⟩ := ha h.1.1.1
  obtain ⟨q,m,hq,he'⟩ := hb h.1.1.2
  refine ⟨p.join q n m,p.join m n q,hp.mul hq h.1.2 h.2,?_⟩
  intro x hx hx'
  dsimp only
  rw [←he x hx hx',←he' x hx hx',
    Band.join_ev _ _ _ _ hp.lp hq.lp hp.ln hq.ln h.1.2,
    Band.join_ev _ _ _ _ hp.lp hq.ln hp.ln hq.lp h.1.2]
  ring

theorem uw_single (j : U) (u : ℕ) : uw (fun i=>if j=i then u else 0)=u*B^j.val := by
  simp [uw,ite_mul]

theorem um_single (j : U) (u : ℕ) : um (fun i=>if j=i then u else 0)=u := by
  simp [um]

theorem limit_single (j : U) (u : ℕ) : Limited (fun i=>if j=i then u else 0) j.val := by
  intro i hi
  exact if_neg (fun h=> (ne_of_lt hi) (congrArg Fin.val h))

theorem scalar_valid (a : Coeff) : Valid (scalar a) (fun _=>a.val) := by
  intro _
  refine ⟨sPos a,sNeg a,?_,fun x _ _=>scalar_ev a x⟩
  refine ⟨?_,?_,?_,?_,limit_single 0 _,limit_single 0 _,?_⟩ <;>
    simp only [sPos,sNeg,Band.single,scalar,uw_single,Fin.val_zero,pow_zero,mul_one,um_single,le_refl]

def mono (j : U) (v : ℕ) : Band := Band.single j (v*unit) (v*unit) v
  (le_of_eq (by push_cast; ring)) (le_of_eq (by push_cast; ring))

theorem exactBase_valid (d v : ℕ) : Valid (exactBase d v) (fun x=>(v:ℝ)*x^d) := by
  intro h
  have hd : d≤20 := of_decide_eq_true h
  let j : U := ⟨d,by omega⟩
  refine ⟨mono j v,mono j 0,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,limit_single j _,limit_single j _,?_⟩ <;>
      simp only [mono,Band.single,uw_single,um_single,j,zero_mul,add_zero,exactBase,le_refl]
  · intro x _ _
    simp [mono,Band.single_ev,j]

theorem Valid.pow (ha : Valid a f) (n : ℕ) : Valid (a.pow n) (fun x=>f x^n) := by
  induction n with
  | zero => simpa [Blk.pow] using exactBase_valid 0 1
  | succ n ih =>
    simpa only [Blk.pow,pow_succ'] using ha.mul ih

end

#print axioms Valid
#print axioms Valid.congr
#print axioms Valid.neg
#print axioms Valid.add
#print axioms Valid.mul
#print axioms uw_single
#print axioms um_single
#print axioms limit_single
#print axioms scalar_valid
#print axioms mono
#print axioms exactBase_valid
#print axioms Valid.pow

end Fast
end KuramotoCore.Round12.SmallSign
