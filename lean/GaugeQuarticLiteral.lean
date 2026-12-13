import GaugeQuarticRange

namespace KuramotoCore.Round12.Quartic.Gauge

def zeroMark (l : KeyForm) : Bool := l.all (fun p=>mark .unit p.2==p.2)

theorem zeroMark_value (V : Key → ℝ) {l : KeyForm} (h : zeroMark l=true) :
    evalKey (V ∘ mark .unit) l=evalKey V l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [zeroMark,List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    rw [evalKey_cons,evalKey_cons,Function.comp_apply,h.1,ih h.2]

theorem Safe.withGate {b : Window} {l : KeyForm} (h : Safe b l) (j : Gate)
    (hz : zeroMark l=true) : Safe b (tint (j.marked b) l) := by
  intro n hn G θ hb ht hd
  rw [tint_value hn G hb.aligned,zeroMark_value _ hz]
  exact mul_nonneg (j.nonneg hb) (h n hn G θ hb ht hd)

/-- A comparison with a supplied literal form. Normalization is only applied
to the input when requested. The output need not be canonical. -/
def feed (norm : Bool) (l : KeyForm) := if norm then canonical l else l

def feedCheck (norm : Bool) (l r : KeyForm) : Bool :=
  decide ((collect (feed norm l ++ negative r)).upper≤0)

theorem feed_sound {norm : Bool} {l r : KeyForm} (h : feedCheck norm l r=true) : Dom l r := by
  intro n hn G θ ha
  have hs : (collect (feed norm l ++ negative r)).upper≤0 := of_decide_eq_true h
  have ht : evalKey (value G θ) (feed norm l)=evalKey (value G θ) l := by
    cases norm
    · rfl
    · exact eval_canonical G ha l
  have hw := Table.value_le_upper (value_abs hn G θ) (value_const hn G θ)
    (collect (feed norm l ++ negative r))
  rw [collect_value,evalKey_append,ht,eval_negative] at hw
  have hz : ((collect (feed norm l ++ negative r)).upper:ℝ)≤0 := by exact_mod_cast hs
  linarith only [hw,hz]

theorem Safe.feed {b : Window} {l r : KeyForm} {norm : Bool}
    (h : Safe b l) (hf : feedCheck norm l r=true) : Safe b r := h.of_dom (feed_sound hf)

end KuramotoCore.Round12.Quartic.Gauge

#print axioms KuramotoCore.Round12.Quartic.Gauge.Safe.withGate
#print axioms KuramotoCore.Round12.Quartic.Gauge.Safe.feed
