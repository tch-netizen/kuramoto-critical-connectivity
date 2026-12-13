import GaugeQuarticNormalize
import QuarticAngular
import QuarticDegree
import QuarticLaplace

noncomputable section
namespace KuramotoCore.Round12.Quartic.Gauge

open Projective
variable {n : ℕ}

/-- Python indexes endpoints x,y before the two independent anchor vertices.
These arguments have ordinary integer frequency. -/
def key (e : Bool) (a b c d : ℤ) : Key := (e,2*c,2*d,2*a,2*b)

def osc4 (θ : Phase n) (a b c d : ℤ) : Four n :=
  fun x y z w => Real.cos (a*θ x+b*θ y+c*θ z+d*θ w)

def angular4 (W : Weight n) (θ : Phase n) (a b c d : ℤ) : ℝ :=
  integrate W (osc4 θ a b c d)

theorem value_key (G : Graph n) (θ : Phase n) (e : Bool) (a b c d : ℤ) :
    value G θ (key e a b c d)=angular4 (wt G e) θ a b c d := by
  rw [key,value_as_waves]
  refine av_congr (fun x=>av_congr (fun y=>?_))
  exact congrArg (wt G e x y * ·) (av_congr (fun z=>av_congr (fun w=>by
    unfold tone osc4
    push_cast
    congr 1
    ring)))

theorem angular4_sub (W V : Weight n) (θ : Phase n) (a b c d : ℤ) :
    angular4 (fun x y=>W x y-V x y) θ a b c d=
      angular4 W θ a b c d-angular4 V θ a b c d := by
  simp only [angular4,integrate,sub_mul,av_sub]

theorem angular4_mul (W : Weight n) (θ : Phase n) (r : ℝ) (a b c d : ℤ) :
    angular4 (fun x y=>r*W x y) θ a b c d=r*angular4 W θ a b c d := by
  simp only [angular4,integrate,mul_assoc,av_mul]

abbrev Pair := ℤ × ℤ × ℤ

def pairArg (θ : Phase n) (u : Pair) (x y z : Fin n) : ℝ :=
  u.1*θ x+u.2.1*θ y+u.2.2*θ z

def pairWave (θ : Phase n) (s : Bool) (x y : Fin n) (u : Pair) : ℝ :=
  av fun z=>osc s (pairArg θ u x y z)

def pairGram (W : Weight n) (θ : Phase n) (u v : Pair) : ℝ :=
  angular4 W θ (u.1-v.1) (u.2.1-v.2.1) u.2.2 (-v.2.2)

theorem pairGram_eq (W : Weight n) (θ : Phase n) (u v : Pair) :
    pairGram W θ u v=av fun x=>av fun y=>W x y*(
      pairWave θ true x y u*pairWave θ true x y v+
      pairWave θ false x y u*pairWave θ false x y v) := by
  have hm (x y z w : Fin n) :
      osc4 θ (u.1-v.1) (u.2.1-v.2.1) u.2.2 (-v.2.2) x y z w=
      Real.cos (pairArg θ u x y z-pairArg θ v x y w) := by
    unfold osc4 pairArg
    push_cast
    congr 1
    ring
  have hf (x y z : Fin n) := funext (hm x y z)
  simp only [pairGram,angular4,integrate,hf,Real.cos_sub,av_add,av_prod,
    pairWave,osc,Bool.false_eq_true,↓reduceIte]

theorem pairGram_positive (W : Weight n) (hw : ∀x y,0≤W x y) (θ : Phase n) :
    Positive (pairGram W θ) := by
  let K := fun x y (u v : Pair) => W x y*(
      pairWave θ true x y u*pairWave θ true x y v+
      pairWave θ false x y u*pairWave θ false x y v)
  have hp (x y : Fin n) : Positive (K x y) :=
    ((pos_rank (pairWave θ true x y)).add (pos_rank (pairWave θ false x y))).mul (hw x y)
  exact pos_congr (pos_av (fun x u v=>av (fun y=>K x y u v))
    (fun x=>pos_av (K x) (hp x))) (pairGram_eq W θ)

theorem force_angular4 (G : Graph n) {θ : Phase n} (h : IsLocalMinimum G θ)
    (a c d : ℤ) :
    value G θ (key true (a+1) (-1) c d)-value G θ (key true (a-1) 1 c d)=0 := by
  let F := fun (x z w : Fin n) => (-2)*Real.sin (a*θ x+c*θ z+d*θ w)
  have he : value G θ (key true (a+1) (-1) c d)-value G θ (key true (a-1) 1 c d)=
      integrate (closedEdge G) (fun x y z w=>F x z w * Real.sin (θ x-θ y)) := by
    simp only [value_key,angular4,int_sub]
    apply int_congr
    intro x y z w
    dsimp only [F]
    rw [← force_trig]
    unfold osc4
    push_cast
    congr 2 <;> ring
  rw [he]
  simp only [integrate,av_mul']
  have hz (x : Fin n) :
      av (fun y=>closedEdge G x y*((av (fun z=>av (F x z)))*Real.sin (θ x-θ y)))=0 := by
    simp_rw [mul_left_comm (closedEdge G x _) (av (fun z=>av (F x z))),av_mul]
    simp only [av,PhysicalDual.localMinimum_closed_row_force G h,zero_div,mul_zero]
  simp only [hz]
  simp [av]

end KuramotoCore.Round12.Quartic.Gauge
end

#print axioms KuramotoCore.Round12.Quartic.Gauge.pairGram_positive
#print axioms KuramotoCore.Round12.Quartic.Gauge.force_angular4
