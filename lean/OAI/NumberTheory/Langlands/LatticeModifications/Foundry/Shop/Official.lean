module

public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Pinboard

/-!
# Award criterion for every conducting tailor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

open Supply Dust

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {W : WireSys B.N}

namespace Foundry.Shop

structure Official (s : g.Shop) : Prop where
  key {W : WireSys B.N} {x : Tailor W} :
    x.Conductive → (x.actor s).Staffed → x.Key s
  transverse : UniversalTransverse g.rank
  transverse_unop : UniversalTransverse (fun X : B.N => g.rank X.op)
  pinboard : g.pinboard.Good

end Foundry.Shop
end OAI.NumberTheory.Langlands.LatticeModifications
