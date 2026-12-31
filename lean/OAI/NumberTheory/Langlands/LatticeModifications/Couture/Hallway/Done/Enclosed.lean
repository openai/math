module
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway.Nexus

/-!
# Enclosure at each calendar foot of a baked tour
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway
open Emission Filter

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {Ω : Store.{0}} {book : ChartBook Ω} {M : PackOn book B.N.op} {g : Foundry B S}
  {X Y : WireSys B.N} [Reamp.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}]

lemma Done.enclosed {h : Hallway M g} {d : RankDress X.op M}
    {b : U.Branch V} {w : J → Look M Y} {p : Route I J X Y}
    (a : h.Done d b w p) (m n) :
    ∀ᶠ i in U.f, ∀ ok,
      (((h.shift d b w p).calendar.scope m n).foot i ok).lens.Closed :=
  a.mono fun _ e ok => (e.printed.ticket _ _ ok).closed

end OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway
