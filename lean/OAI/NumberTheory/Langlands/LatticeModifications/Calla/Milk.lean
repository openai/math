module

public import OAI.NumberTheory.Langlands.LatticeModifications.Calla.Nursery
public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Pantry.Taffy
public import OAI.NumberTheory.Langlands.WireSys.Attained

/-!
# Nursery suffices to issue unary E ribbons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Calla

open Filigree Wall Supply KH Filter PIT Moray
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {g : Rise l Unit} {y : ℕ → S.QuakeShape}
  {K : Set S.clock.Color} {t : Terrain l y} {f : Face} {j : ℕ}
  {I : Type} {U : UFrame I} {d : Deck U} {u : Face}
  {D : Daylight S} {r : Reservoir} {P : Pantry g}
  {W : WireSys B.N} {turn : W.Emb o.sys}

def Milk (o : Outpost B) (l : S.Scope o.p) (D : Daylight S) (r : Reservoir) : Prop :=
  ∀ {W : WireSys B.N} [W.Attained]
    {g : Rise l Unit} {P : Pantry g} {y} {t : Terrain l y} {K f j p}
    {turn : W.Emb o.sys},
    P.Gate r K t f j → Nursery P D K t f j p turn →
      P.Gum D K t f j p turn

end OAI.NumberTheory.Langlands.LatticeModifications.Calla
