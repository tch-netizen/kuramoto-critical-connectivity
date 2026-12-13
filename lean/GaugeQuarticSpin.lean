import GaugeQuarticAngular

noncomputable section
namespace KuramotoCore.Round12.Quartic.Gauge

open Projective
variable {n : ℕ}

abbrev Vertex := ℤ × ℤ

def vertexArg (θ : Phase n) (u : Vertex) (x z : Fin n) : ℝ :=
  u.1*θ x+u.2*θ z

def vertexWave (θ : Phase n) (s : Bool) (u : Vertex) (x : Fin n) : ℝ :=
  av fun z=>osc s (vertexArg θ u x z)

def inner (θ : Phase n) (u v : Vertex) (x y : Fin n) : ℝ :=
  vertexWave θ true u x*vertexWave θ true v y+
  vertexWave θ false u x*vertexWave θ false v y

def degreeGram (W : Weight n) (θ : Phase n) (u v : Vertex) : ℝ :=
  angular4 W θ (u.1-v.1) 0 u.2 (-v.2)

def crossGram (W : Weight n) (θ : Phase n) (u v : Vertex) : ℝ :=
  angular4 W θ u.1 (-v.1) u.2 (-v.2)

theorem inner_eq (θ : Phase n) (u v : Vertex) (x y : Fin n) :
    av (fun z=>av (fun w=>Real.cos (vertexArg θ u x z-vertexArg θ v y w)))=
      inner θ u v x y := by
  simp only [Real.cos_sub,av_add,av_prod,inner,vertexWave,osc,Bool.false_eq_true,↓reduceIte]

theorem degreeGram_eq (W : Weight n) (θ : Phase n) (u v : Vertex) :
    degreeGram W θ u v=av (fun x=>av fun y=>W x y*inner θ u v x x) := by
  refine av_congr (fun x=>av_congr (fun y=>?_))
  rw [←inner_eq]
  congr 1
  refine av_congr fun z=>av_congr fun w=>?_
  unfold osc4 vertexArg
  push_cast
  congr 1
  ring

theorem crossGram_eq (W : Weight n) (θ : Phase n) (u v : Vertex) :
    crossGram W θ u v=av (fun x=>av fun y=>W x y*inner θ u v x y) := by
  refine av_congr (fun x=>av_congr (fun y=>?_))
  rw [←inner_eq]
  congr 1
  refine av_congr fun z=>av_congr fun w=>?_
  unfold osc4 vertexArg
  push_cast
  congr 1
  ring

theorem degreeGram_positive (W : Weight n) (hw : ∀x,0≤av (W x)) (θ : Phase n) :
    Positive (degreeGram W θ) := by
  let K := fun x (u v : Vertex)=>av (W x)*inner θ u v x x
  have hp (x : Fin n) : Positive (K x) :=
    ((pos_rank (fun u=>vertexWave θ true u x)).add
      (pos_rank (fun u=>vertexWave θ false u x))).mul (hw x)
  apply pos_congr (pos_av K hp)
  intro u v
  rw [degreeGram_eq]
  simp only [av_mul',K]

theorem crossGram_positive (G : Graph n) (θ : Phase n) :
    Positive (crossGram (wt G false) θ) := by
  apply pos_congr ((pos_rank (fun u=>av (vertexWave θ true u))).add
    (pos_rank (fun u=>av (vertexWave θ false u))))
  intro u v
  rw [crossGram_eq]
  simp only [wt,Bool.false_eq_true,↓reduceIte,one_mul,inner,av_add,av_prod]

theorem angular4_shift (W : Weight n) (θ : Phase n) (a b c d : ℤ) :
    angular4 W θ (a+1) (b-1) c d+angular4 W θ (a-1) (b+1) c d=
      angular4 (fun x y=>W x y*(2*Real.cos (θ x-θ y))) θ a b c d := by
  have ht (x y z w : Fin n) :
      osc4 θ (a+1) (b-1) c d x y z w + osc4 θ (a-1) (b+1) c d x y z w =
      2*Real.cos (θ x-θ y)*osc4 θ a b c d x y z w := by
    let t := a*θ x+b*θ y+c*θ z+d*θ w
    unfold osc4
    push_cast
    rw [show ((a:ℝ)+1)*θ x+((b:ℝ)-1)*θ y+(c:ℝ)*θ z+(d:ℝ)*θ w=t+(θ x-θ y)
      by dsimp only [t]; ring,
      show ((a:ℝ)-1)*θ x+((b:ℝ)+1)*θ y+(c:ℝ)*θ z+(d:ℝ)*θ w=t-(θ x-θ y)
      by dsimp only [t]; ring,Real.cos_add,Real.cos_sub t (θ x-θ y)]
    dsimp only [t]
    ring
  unfold angular4
  rw [int_add]
  simp only [integrate,ht,av_mul,mul_assoc]

def hessGram (G : Graph n) (θ : Phase n) (u v : Vertex) : ℝ :=
  let K := angular4 (wt G true) θ
  K (u.1-v.1+1) (0-1) u.2 (-v.2)+K (u.1-v.1-1) (0+1) u.2 (-v.2)-
    (K (u.1+1) (-v.1-1) u.2 (-v.2)+K (u.1-1) (-v.1+1) u.2 (-v.2))

theorem hessGram_eq (G : Graph n) (θ : Phase n) (u v : Vertex) :
    hessGram G θ u v =
      lap G θ (vertexWave θ true) u v+lap G θ (vertexWave θ false) u v := by
  let W := fun x y=>wt G true x y*(2*Real.cos (θ x-θ y))
  let B := fun x y=>edgeCos G θ x y*(inner θ u v x x-inner θ u v x y)
  have hs : hessGram G θ u v=degreeGram W θ u v-crossGram W θ u v := by
    simp only [hessGram,angular4_shift]
    rfl
  have hb : hessGram G θ u v=av (fun x=>av (fun y=>B x y+B y x)) := by
    have he : av (fun x=>av (fun y=>B y x))=av (fun x=>av (fun y=>B x y)) := av_comm _
    rw [hs,degreeGram_eq,crossGram_eq]
    simp only [av_add,he]
    rw [←av_sub,←av_add]
    apply av_congr
    intro x
    rw [←av_sub,←av_add]
    apply av_congr
    intro y
    simp only [B,W,edgeCos,wt,↓reduceIte]
    ring
  rw [hb]
  unfold lap
  rw [←av_add]
  apply av_congr
  intro x
  rw [←av_add]
  apply av_congr
  intro y
  simp only [B,inner,edgeCos_symm G θ y x]
  ring

theorem hessGram_positive (G : Graph n) {θ : Phase n} (h : IsLocalMinimum G θ) :
    Positive (hessGram G θ) :=
  pos_congr ((lap_positive G h (vertexWave θ true)).add
    (lap_positive G h (vertexWave θ false))) (hessGram_eq G θ)

end KuramotoCore.Round12.Quartic.Gauge
end

#print axioms KuramotoCore.Round12.Quartic.Gauge.degreeGram_positive
#print axioms KuramotoCore.Round12.Quartic.Gauge.crossGram_positive
#print axioms KuramotoCore.Round12.Quartic.Gauge.hessGram_positive
