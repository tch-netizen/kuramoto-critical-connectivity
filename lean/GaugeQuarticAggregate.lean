import GaugeQuarticScale
import QuarticAggregation

namespace KuramotoCore.Round12.Quartic.Gauge

noncomputable def evalKey (v : Key → ℝ) (l : KeyForm) : ℝ :=
  (l.map (fun p => (p.1:ℝ)*v p.2)).sum

@[simp] theorem evalKey_nil (v : Key → ℝ) : evalKey v []=0 := rfl

@[simp] theorem evalKey_cons (v : Key → ℝ) (p : ℤ × Key) (l : KeyForm) :
    evalKey v (p::l)=(p.1:ℝ)*v p.2+evalKey v l := rfl

@[simp] theorem evalKey_append (v : Key → ℝ) (l m : KeyForm) :
    evalKey v (l++m)=evalKey v l+evalKey v m := by simp [evalKey]

theorem evalKey_flatMap {α : Type} (v : Key → ℝ) (l : List α) (f : α → KeyForm) :
    evalKey v (l.flatMap f)=(l.map (fun i => evalKey v (f i))).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,evalKey_append,ih,List.map_cons,List.sum_cons]

def reduceTerm (hi second den : ℤ) (x : ℤ × Key) : ℤ × Key :=
  let k := normKey x.2
  (x.1 * factor hi second den k,k)

def collect : KeyForm → Table
  | [] => .empty
  | x::l => Table.insert (bucket x.2) x.2 x.1 (collect l)

theorem collect_value (v : Key → ℝ) (l : KeyForm) :
    Table.value v (collect l)=evalKey v l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [collect,Table.value_insert,ih,evalKey_cons]

variable {n : ℕ} {θ : Phase n} {hi second den : ℤ}

theorem reduced_value (G : Graph n) (ha : Aligned θ) (hb : Bounds θ hi second den)
    (l : KeyForm) :
    evalKey (scaled G θ hi second den) (l.map (reduceTerm hi second den))=
    (den:ℝ)^4*evalKey (value G θ) l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,evalKey_cons,ih,evalKey_cons,mul_add]
    congr 1
    simp only [reduceTerm,scaled,Int.cast_mul,value_normKey G ha]
    have hp := (hb.factor_pos (normKey x.2)).ne'
    field_simp
    ring

def checkKeys (hi second den : ℤ) (l : KeyForm) :=
  decide ((collect (l.map (reduceTerm hi second den))).upper<0)

theorem checkKeys_negative (G : Graph n) (hn : 0<n)
    (ha : Aligned θ) (hb : Bounds θ hi second den)
    {l : KeyForm} (hc : checkKeys hi second den l=true) :
    evalKey (value G θ) l<0 := by
  have hh : (collect (l.map (reduceTerm hi second den))).upper<0 := of_decide_eq_true hc
  have hw := Table.value_le_upper (scaled_abs hb hn G) (scaled_zero hb hn G)
    (collect (l.map (reduceTerm hi second den)))
  rw [collect_value,reduced_value G ha hb] at hw
  have hd : (0:ℝ)<den := Int.cast_pos.mpr hb.den_pos
  apply (mul_lt_mul_left (show (0:ℝ)<(den:ℝ)^4 by positivity)).mp
  rw [mul_zero]
  exact hw.trans_lt (by exact_mod_cast hh)

end KuramotoCore.Round12.Quartic.Gauge

#print axioms KuramotoCore.Round12.Quartic.Gauge.checkKeys_negative
