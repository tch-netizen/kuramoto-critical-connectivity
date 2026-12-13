import SmallArcSoloCheck

noncomputable section
namespace KuramotoCore.Round12.SmallArc.Scalar
open Arc SmallSign Model
open SectorTrial (symmSum)

def trio (C : Fin 4 → Mass) (A : Fin 4 → Model) (i : Fin 4) (s : Bool)
    (a b c : Fin 4) : Sextic Coeff :=
  let p := fun j k l=>solo (A j) i s (C k) (C l)
  p a b c+p a c b+p b a c+p b c a+p c a b+p c b a

theorem trio_eq (j : Fin 12) (A : Fin 4 → Model) (U : Point) (a b c : Fin 4) :
    (trio (boxCorners j) A U.i (Model.sign U) a b c).ev Coeff.val (1-|U.z|) |U.z|=
    (1+4*|U.z|)^4*symmSum (fun k l m=>(A k).rule.cross U (corners j l) (corners j m)) a b c := by
  have hh (l : Fin 4) : realMass (boxCorners j l)=corners j l := funext (boxCorners_val j l)
  simp only [trio,Sextic.add_ev,solo_eq,hh,symmSum,mul_add]

def active (j : Fin 12) (i a b c : Fin 4) : Bool :=
  decide (i≠2 ∧ siteId j a=2 ∧ siteId j b=2 ∧ siteId j c=2)

def test (j : Fin 12) (A : Fin 4 → Model) (i : Fin 4) (s : Bool)
    (a b c : Fin 4) : Bool :=
  Sextic.check 10 ((trio (boxCorners j) A i s a b c).upper (active j i a b c))

theorem test_sound {j : Fin 12} {A : Fin 4 → Model} (U : Point) (hU : U.Valid)
    {a b c : Fin 4} (h : test j A U.i (Model.sign U) a b c)
    (hz : active j U.i a b c →
      (trio (boxCorners j) A U.i (Model.sign U) a b c).a.val=0) :
    symmSum (fun k l m=>(A k).rule.cross U (corners j l) (corners j m)) a b c≤0 := by
  have hs : |U.z|≤1 := by
    rw [Point.z,abs_div,abs_of_pos hU.pos,div_le_one hU.pos]
    exact hU.sector
  have hp := Sextic.upper_sound h hz (1-|U.z|) |U.z| (sub_nonneg.mpr hs) (abs_nonneg _)
  rw [trio_eq] at hp
  exact nonpos_of_mul_nonpos_right hp (by positivity)

theorem sorted_sum (f : SectorTrial.Cube 4)
    (h : ∀a b c : Fin 4,a≤b → b≤c → symmSum f a b c≤0)
    (a b c : Fin 4) : symmSum f a b c≤0 := by
  rcases le_total a b with hab|hab
  · rcases le_total b c with hbc|hbc
    · exact h a b c hab hbc
    rcases le_total a c with hac|hac
    · simpa only [symmSum,add_assoc,add_left_comm,add_comm] using h a c b hac hbc
    · simpa only [symmSum,add_assoc,add_left_comm,add_comm] using h c a b hac hab
  · rcases le_total a c with hac|hac
    · simpa only [symmSum,add_assoc,add_left_comm,add_comm] using h b a c hab hac
    rcases le_total b c with hbc|hbc
    · simpa only [symmSum,add_assoc,add_left_comm,add_comm] using h b c a hbc hac
    · simpa only [symmSum,add_assoc,add_left_comm,add_comm] using h c b a hbc hab

def Row (j : Fin 12) (A : Fin 4 → Model) (i : Fin 4) (s : Bool) : Prop :=
  ∀a b c : Fin 4, a≤b → b≤c → test j A i s a b c

instance (j : Fin 12) (A : Fin 4 → Model) (i : Fin 4) (s : Bool) :
    Decidable (Row j A i s) := by unfold Row; infer_instance

end KuramotoCore.Round12.SmallArc.Scalar
end

#print axioms KuramotoCore.Round12.SmallArc.Scalar.test_sound
#print axioms KuramotoCore.Round12.SmallArc.Scalar.sorted_sum
