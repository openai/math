module

public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.View

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Legation Tender

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} [GenericKit.{0}] [VelocityKit.{0}] {W : WireSys B.N} {D : Type}

/-- A literal unary tariff credential across the entire roster. -/
def Legation.Globe (x : D → Row S W) (f : Face) : Prop :=
  ∃ q : Quote S W, ∀ {I : Type} (U : UFrame I),
    Ripe (fun _ => q) U f ∧ ∀ d, Refines (fun _ => q) (fun _ => (x d).toll) U f

namespace Twilight

structure Daisle (S : FieldSetup F) (B : Backdrop)
    (good : ∀ o : Outpost B, S.Scope o.p → Prop) : Prop where
  globe {D : Type} [Nonempty D] {X W : WireSys B.N} {v : View S X W}
      {rs : D → Rower S X W} {f : Face} {x : Col → S.clock.Color} :
    v.Morning rs f x → (∀ d, good (rs d).o (rs d).l) →
      Globe (fun d => (rs d).row v.style x) f

end Twilight
end OAI.NumberTheory.Langlands.LatticeModifications
