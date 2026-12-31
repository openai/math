module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Vineyard.Site
public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Rainbow
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Flare.Sparks
public import OAI.NumberTheory.Langlands.LatticeModifications.Zither.Plans

/-!
# Geometric calibration for a station

`Fair`: geometry plus the plans to issue measurements at both slots.
Make the choice of face explicit; ultimately it's the face of the
appointment, but here all purely geometric.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false

open Supply

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  {q : Nat.Primes} {l : S.Scope q}

namespace Vineyard

variable {g : Rise l Unit} (v : Vineyard g)

abbrev plans : Zither.Plans g v.t v.θ :=
  { K := v.K
    salon := v.salon
    j := 1
    a := v.a }

structure Fair (D : Daylight S) (r : Wall.Reservoir) (f : Face) : Prop where
  sky : v.θ.Sky D (⟨pure ()⟩ : UFrame Unit) f (fun _ => v.t) v.t
  harmonious : v.plans.Harmonious D r
  rainbow : Sponge.Rainbow v.t v.θ
  sparks : v.salon.flare.Sparks

end Vineyard
end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
