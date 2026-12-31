module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Landing
public import OAI.NumberTheory.Langlands.Imprint

/-!
# Sharp rectangular budget for native and joint labels

Cost of a plaque root is label mass divided by the compact stabilizer
volume (using the label meter, not the dummy measure of joint plaques).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign

open Set Filter _root_.Topology MulOpposite
open FieldSetup MGL Sampling

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {I D X : Type}


def ordinary (l : S.Scope p) (I : Type) : Landing l I (I → AutoSpace S.n F) :=
  ⟨id,univ⟩

def ticketed (l : S.Scope p) (Ω : Set (Offset S.n F)) (k : Jordan (Offset.Haar S.n F S.b)) :
    Landing l (Bool × Unit) (l.Imprint Ω) where
  label x i := Plaque.Geo.Track.leg i.1 x i.2
  support := {x | x.g () ∈ k}

class HaveLandings : Prop where
  ordinary_tame {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} (l : S.Scope p) (I : Type) [Fintype I] [DecidableEq I] :
    letI := (l.setting I).action
    (ordinary l I).Tame (fun r : PlaqueRoot (l.setting I).plaques =>
      (l.geometry.pi I).μ.real r.S / (l.geometry.pi I).vol.real ↑r.K)
  ticketed_tame {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} (l : S.Scope p) {Ω : Set (Offset S.n F)} (h : Ω.Nonempty)
    (k : Jordan (Offset.Haar S.n F S.b)) (hk : ↑k ⊆ Ω) :
    letI := (l.imprint h).action
    (ticketed l Ω k).Tame (fun r : PlaqueRoot (l.imprint h).plaques =>
      l.fare k r.S / (l.geometry.pi Unit).vol.real ↑r.K)

end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
