module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Deal
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Serves

/-!
Recutting a station to a patch: interface.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

variable [Reamp.{0}] [Serre.Available.{0}]
variable {I : Type} {U : UFrame I}

/-- Same station data; crop the recipe. -/
abbrev Station.crop (H : Station W U) (Ω : Worth.Mask S) : Station W U :=
  { H with r := H.r.crop (some Ω) }

/-- Availability of serving after cropping at an allowed mask. -/
structure Prune [VelocityKit.{0}] (W : Palace S) (D : Daylight S) (r : Wall.Reservoir) : Prop where
  crop {I : Type} {U : UFrame I} {H : Station W U} {C : Worth.Patch S} {Ω : Worth.Mask S} :
    H.Serves D r C → C.Allows Ω → (H.crop Ω).Serves D r (some Ω)

namespace Station

open DG
open scoped Ac

variable [Db.Law] (H : Station W U) {c : Seal.Mode} {e : H.spool}
  (y : H.Y c e) (x : H.X c e)
  {Ω : Worth.Mask S} {C : Worth.Patch S}

lemma dealAt_crop_ker (i j) (w) :
    ((H.crop Ω).dealAt (Worth.Patch.area (some Ω)) y x).ker i j w =
      (H.dealAt C.area y x).ker i j (Ω ⊓ w) :=
  rfl

lemma dealAt_crop_mass (yes : C.Allows Ω) (i j) (w) :
    ((H.crop Ω).dealAt (Worth.Patch.area (some Ω)) y x).mass i j w =
      (H.dealAt C.area y x).mass i j (Ω ⊓ w) := by
  have h : Worth.Patch.area (some Ω) w = C.area (Ω ⊓ w) :=
    (yes.mono inf_le_left).area.symm
  exact congrArg (· * _) h

end Station
end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
