import HullCoeffs

noncomputable section
namespace KuramotoCore.Round12.Hull
open Real Arc.Digits

structure Point where
  d : E
  c : E
  s : E

def ray (k : Fin 4) (u v : E) : Point :=
  let a := v^2-u^2
  let b := 2*u*v
  ⟨v^2+u^2, ![a,0-b,0-a,b] k, ![b,a,0-b,0-a] k⟩

def Rep (t : Point) (X Y x L : ℝ) : Prop :=
  E.val X Y t.d=L ∧ E.val X Y t.c=L*cos x ∧ E.val X Y t.s=L*sin x

def Point.harm (t : Point) : ℕ → E × E
  | 0 => (1,0)
  | n+1 =>
    let z := t.harm n
    (z.1*t.c-z.2*t.s,z.1*t.s+z.2*t.c)

variable {t : Point} {X Y x L : ℝ}

theorem rep_harm (h : Rep t X Y x L) (n : ℕ) :
    E.val X Y (t.harm n).1=L^n*cos (n*x) ∧ E.val X Y (t.harm n).2=L^n*sin (n*x) := by
  induction n with
  | zero => simp [Point.harm]
  | succ n ih =>
    simp only [Point.harm,E.val_add,E.val_sub,E.val_mul,h.2.1,h.2.2,ih.1,ih.2,
      Nat.cast_succ,add_mul,one_mul,Real.cos_add,Real.sin_add,pow_succ]
    constructor <;> ring

def Point.vec (t : Point) : Fin 15 → E :=
  ![t.d^7,(t.harm 1).1*t.d^6,(t.harm 1).2*t.d^6,(t.harm 2).1*t.d^5,(t.harm 2).2*t.d^5,(t.harm 3).1*t.d^4,(t.harm 3).2*t.d^4,(t.harm 4).1*t.d^3,(t.harm 4).2*t.d^3,(t.harm 5).1*t.d^2,(t.harm 5).2*t.d^2,(t.harm 6).1*t.d^1,(t.harm 6).2*t.d^1,(t.harm 7).1,(t.harm 7).2]

theorem rep_vec (h : Rep t X Y x L) : ∀ i,E.val X Y (t.vec i)=L^7*b7 x i := by
  have hc := fun n => (rep_harm h n).1
  have hs := fun n => (rep_harm h n).2
  intro i
  fin_cases i <;> norm_num [Point.vec,b7,h.1,hc,hs] <;> ring

theorem chart (x : ℝ) : ∃ (k : Fin 4) (r : ℝ), 0≤r ∧ r≤1 ∧
    ∀(u v : E) (X Y : ℝ), 0<E.val X Y v → E.val X Y u=r*E.val X Y v →
    ∃L : ℝ, 0<L ∧ Rep (ray k u v) X Y x L := by
  have h : ∃ (k : Fin 4) (a b : ℝ), 0≤a ∧ 0≤b ∧ a^2+b^2=1 ∧
      ![a,-b,-a,b] k=cos x ∧ ![b,a,-b,-a] k=sin x := by
    have hc := sin_sq_add_cos_sq x
    rcases le_total 0 (cos x) with h₁|h₁ <;> rcases le_total 0 (sin x) with h₂|h₂
    · exact ⟨0,cos x,sin x,h₁,h₂,by linarith,rfl,rfl⟩
    · exact ⟨3,-sin x,cos x,by linarith,h₁,by nlinarith,by simp,by simp⟩
    · exact ⟨1,sin x,-cos x,h₂,by linarith,by nlinarith,by simp,by simp⟩
    · exact ⟨2,-cos x,-sin x,by linarith,by linarith,by nlinarith,by simp,by simp⟩
  obtain ⟨k,a,b,ha,hb,ht,hc,hs⟩ := h
  have hd : 0<1+a := by positivity
  have hb' : b≤1 := by nlinarith [sq_nonneg a]
  refine ⟨k,b/(1+a),by positivity,(div_le_iff₀ hd).mpr (by linarith),?_⟩
  intro u v X Y hv hu
  let l := (E.val X Y v)^2+(E.val X Y u)^2
  have h₁ : (E.val X Y v)^2-(E.val X Y u)^2=l*a := by
    unfold l
    rw [hu]
    field_simp
    linear_combination -(1+a)*(E.val X Y v)^2*ht
  have h₂ : 2*E.val X Y u*E.val X Y v=l*b := by
    unfold l
    rw [hu]
    field_simp
    linear_combination -(1+a)*b*(E.val X Y v)^2*ht
  refine ⟨l,by unfold l; positivity,?_,?_⟩
  · simp [ray,l]
  rw [← hc,← hs]
  fin_cases k <;> norm_num [ray,h₁,h₂]

end KuramotoCore.Round12.Hull
end

#print axioms KuramotoCore.Round12.Hull.chart
