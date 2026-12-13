import HullPairs
import HullRowCheck
import HullPhysical

noncomputable section
namespace KuramotoCore.Round12.Cone
open Real Arc.Digits Hull

abbrev Vec := Fin 15 → ℤ
abbrev Mat := Fin 15 → Fin 15 → ℤ

structure Cert where
  W : Vec
  F : Vec
  H : Vec
  L : Fin 10 → Fin 10 → ℤ
  M : Mat
  D : Mat
  Z : Fin 10 → Vec
  lam : Fin 10 → Fin 10 → ℕ
  gap : ℤ
  mu : ℤ

def Cert.P (p : Cert) (x y : ℝ) :=
  dotProduct (b7 x) ((castEntries p.D).mulVec (b7 y))

def Cert.K (p : Cert) (x y : ℝ) :=
  poly p.W x+poly p.W y+sin (x-y)*(poly p.F x-poly p.F y)+
  cos (x-y)*dotProduct (c5 x-c5 y) ((castEntries p.L).mulVec (c5 x-c5 y))

def basis (k i : Fin 15) : ℤ := if k=i then 1 else 0

def Cert.Balanced (p : Cert) : Prop := ∀i j,
  10000*(p.D i j+p.M i j+p.gap*basis 0 i*basis 0 j+
    (∑a,∑b,(p.lam a b:ℤ)*p.Z a i*p.Z b j)-p.H i*basis 8 j-p.H j*basis 8 i)=
  p.mu*(p.W i*basis 0 j+p.W j*basis 0 i)

structure Cert.Valid (p : Cert) : Prop where
  budget : p.Balanced
  margin : 0<p.gap
  hL : (castEntries p.L).PosSemidef
  hM : (castEntries p.M).PosSemidef
  degree : ∀x,0≤poly p.W x
  major : ∀x y,0≤p.P x y
  paid : ∀x y,p.K x y≤p.P x y

def side (z : Vec) (v : Fin 15 → ℝ) := dotProduct v (fun i=>(z i:ℝ))

def moments {n : ℕ} (θ : Phase n) (k : Fin 15) : ℝ :=
  Quartic.av (fun i=>b7 (θ i) k)

end KuramotoCore.Round12.Cone
end
