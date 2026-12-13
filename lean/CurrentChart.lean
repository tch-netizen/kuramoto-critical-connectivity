import CurrentFields

noncomputable section
namespace KuramotoCore.Round12.Current
open Real QuarterSupport Hull Arc.Digits

abbrev Index := Fin 4 × Bool

def par (s : Bool) (u : E) := if s then (0-169)*u else 169*u

def slope (s : Bool) : ℝ := if s then -(169/408) else 169/408

def sectorRay (i : Index) (u v : E) := ray i.1 (par i.2 u) (408*v)

theorem par_val (s : Bool) (u : E) (X Y : ℝ) :
    E.val X Y (par s u) = slope s * 408 * E.val X Y u := by
  cases s <;> norm_num [par,slope]

theorem sector_rep (i : Index) (u v : E) (X Y r : ℝ) (hu : E.val X Y u=r*E.val X Y v) :
    Rep (sectorRay i u v) X Y (spin i.1 (slope i.2*r))
      ((E.val X Y v)^2*(408^2*(1+(slope i.2*r)^2))) := by
  have he : E.val X Y (par i.2 u)=slope i.2*r*E.val X Y (408*v) := by
    rw [par_val,hu,E.val_mul,E.val_num]
    norm_num
    ring
  have h := ray_rep i.1 _ _ X Y _ he
  rw [E.val_mul,E.val_num,mul_pow,mul_assoc] at h
  convert h using 1
  norm_num
  ring

theorem sector_chart {k : Fin 4} {x : ℝ} (hx : Sector k x) :
    ∃ (s : Bool) (r : ℝ), 0≤r ∧ r≤1 ∧
      ∀(u v : E) (X Y : ℝ), 0<E.val X Y v → E.val X Y u=r*E.val X Y v →
      ∃L : ℝ, 0<L ∧ Rep (sectorRay (k,s) u v) X Y x L := by
  obtain ⟨t,m,he,ht⟩ := hx
  have hi := abs_le.mp ht
  have h0 : 0≤cos t := cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos,hi.1],by linarith [Real.pi_pos,hi.2]⟩
  have h2 : 0≤cos (2*t) := cos_nonneg_of_mem_Icc
    ⟨by linarith [hi.1],by linarith [hi.2]⟩
  rw [cos_two_mul] at h2
  have hA : |sin t|≤cos t :=
    le_of_sq_le_sq (by rw [sq_abs]; linarith only [h2,sin_sq_add_cos_sq t]) h0
  have hB : |sin t|≤70711/100000 :=
    le_of_sq_le_sq (by rw [sq_abs]; linarith only [h2,sin_sq_add_cos_sq t]) (by norm_num)
  have hh : x=angle k+t+(m:ℝ)*(2*π) := by rw [he]; ring
  have hc : ![cos t,-sin t,-cos t,sin t] k=cos x := by
    rw [hh,cos_add_int_mul_two_pi,cos_add,(angle_trig k).1,(angle_trig k).2]
    fin_cases k <;> norm_num [quarterCos,quarterSin]
  have hs : ![sin t,cos t,-sin t,-cos t] k=sin x := by
    rw [hh,sin_add_int_mul_two_pi,sin_add,(angle_trig k).1,(angle_trig k).2]
    fin_cases k <;> norm_num [quarterCos,quarterSin]
  have hd : 0<1+cos t := by positivity
  let r := 408*|sin t|/(169*(1+cos t))
  obtain ⟨s,hsg⟩ : ∃s,slope s*r=sin t/(1+cos t) := by
    rcases le_total 0 (sin t) with hu|hu
    · refine ⟨false,?_⟩
      simp only [r,slope,Bool.false_eq_true,if_false,abs_of_nonneg hu]
      field_simp
      ring
    · refine ⟨true,?_⟩
      simp only [r,slope,if_true,abs_of_nonpos hu]
      field_simp
      ring
  refine ⟨s,r,by unfold r; positivity,?_,?_⟩
  · unfold r
    rw [div_le_iff₀ (by positivity : 0<169*(1+cos t))]
    linarith only [hA,hB]
  intro u v X Y hv hu
  let U := par s u
  let V := (408:E)*v
  have hV : 0<E.val X Y V := by
    simp only [V,E.val_mul,E.val_num]
    positivity
  have hU : E.val X Y U=sin t/(1+cos t)*E.val X Y V := by
    rw [←hsg]
    unfold U V
    rw [par_val,hu,E.val_mul,E.val_num]
    norm_num
    ring
  let l := (E.val X Y V)^2+(E.val X Y U)^2
  have h₁ : (E.val X Y V)^2-(E.val X Y U)^2=l*cos t := by
    unfold l
    rw [hU]
    field_simp
    linear_combination -(1+cos t)*(E.val X Y V)^2*(sin_sq_add_cos_sq t)
  have h₂ : 2*E.val X Y U*E.val X Y V=l*sin t := by
    unfold l
    rw [hU]
    field_simp
    linear_combination -(1+cos t)*sin t*(E.val X Y V)^2*(sin_sq_add_cos_sq t)
  change ∃L : ℝ,0<L ∧ Rep (ray k U V) X Y x L
  refine ⟨l,by unfold l; positivity,?_,?_⟩
  · simp [ray,l]
  rw [←hc,←hs]
  fin_cases k <;> norm_num [ray,h₁,h₂]

end KuramotoCore.Round12.Current
end

#print axioms KuramotoCore.Round12.Current.sector_chart
