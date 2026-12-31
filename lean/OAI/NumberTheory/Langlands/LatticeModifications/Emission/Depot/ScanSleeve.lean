module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Sleeve
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ScanLaw

/-!
Scan sleeve.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Emission _root_.CategoryTheory Filter

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Script}
variable {I : Type} {U : UFrame I}

namespace Emission.Depot

open Lab

variable {R : Theme I} {x : Years K R} {c : Face}
variable {L : Type} {X : UFrame L} {I' : L → Type} {U' : ∀ h, UFrame (I' h)}

abbrev ScanSleeve (D : Depot K) (x : Years K R) (f : (X.bind U').Reindex U)
    (c : Face) (m : R.Records)
    (p : (D.Venue U x c m).C.Obj → ℂ) (q : ∀ h, ((D.crowd x f c m).A h).C.Obj → ℂ) :=
  Venue.Sleeve (A := D.Venue U x c m) X _ (D.scan x f c m) p q

end Emission.Depot
end OAI.NumberTheory.Langlands.LatticeModifications
