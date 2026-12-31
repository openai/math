module

public import OAI.NumberTheory.Langlands.LatticeModifications.Quote

/-!
# Actual Agenda feasibility
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place
open Filter
open scoped _root_.Topology Ac

class BidRule [GenericKit.{0}] [VelocityKit.{0}] : Prop where
  supple {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
      {I : Type} (o : Outpost B) {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
      {T : I → Terrain l y} {t : Terrain l y} {U : UFrame I} {f} :
    Terrain.Climate U f T t →
    (∀ A z, Tender.Rate U f A z → (Terrain.cap o T t z A).Efficient U) →
    Tender.Supple (Tender.actual o T) U f
  rich {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
      {I : Type} (o : Outpost B) {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
      {T : I → Terrain l y} {t : Terrain l y} {U : UFrame I} {f} :
    Terrain.Climate U f T t →
    (∀ A z, Tender.Rate U f A z → (Terrain.cap o T t z A).Valid U) →
    (∀ A z, Tender.Rate U f A z → Terrain.Paid o T t U z A) →
    Tender.Rich (Tender.actual o T) U f

end OAI.NumberTheory.Langlands.LatticeModifications.Place
