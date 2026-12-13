import SmallSignFastWitness

namespace KuramotoCore.Round12.SmallSign
namespace Fast
noncomputable section

def seeded (χ : Mode) (l : Terms Coeff) (k : ℕ) (neg : Bool) : ℕ :=
  (faster neg (baseX χ) (baseY χ) l &&& suffixMask true k)

def pass (χ : Mode) (l : Terms Coeff) (k : ℕ) (t : Cert) : Bool :=
  ready l k && walk t (start (seeded χ l k false)) (start (seeded χ l k true))

def passCritical (l : Terms Coeff) (q m : Coeff) (t : Cert) : Bool :=
  let u := seeded .forward l 3 false
  let v := seeded .forward l 3 true
  ready l 3 && sqReady q m && decide (q.box.lo≤10^30) &&
    walkTwo t (start u) (start v) (start (u+boost*sqAdd q)) (start (v+boost*sqSub q))


variable {l : Terms Coeff} {k : ℕ} {t : Cert} {χ : Mode} {q m : Coeff}

theorem passed (h : pass χ l k t) : check χ l k t := by
  simp only [check,pass,Bool.and_eq_true,seeded,first] at h ⊢
  obtain ⟨w⟩ := witness h.1
  simpa only [w.spread] using h

theorem critical_passed (h : passCritical l q m t) : checkCritical l q m t := by
  simp only [checkCritical,passCritical,Bool.and_eq_true,seeded,first] at h ⊢
  obtain ⟨w⟩ := witness h.1.1.1
  simpa only [w.spread] using h

end

#print axioms seeded
#print axioms pass
#print axioms passCritical
#print axioms passed
#print axioms critical_passed

end Fast
end KuramotoCore.Round12.SmallSign
