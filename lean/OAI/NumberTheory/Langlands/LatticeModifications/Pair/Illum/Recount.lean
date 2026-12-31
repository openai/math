module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Tally
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Hum.Track
public import OAI.NumberTheory.Langlands.LatticeModifications.Reprises

/-!
# Recounting reprises
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT DG Lab

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
variable {κ : TFun N f.K} {c : Seal.Mode}


/-- Criteria for returning wages to tally. -/
structure Recognition (f : Starlight) (κ : TFun N f.K) : Prop where
  bright : f.Bright
  greeting : Greeting (κ.seq f.t)
  hc : (κ.seq f.t).HC

/-- Counts via reprise at bare aperture. -/
class RecountLaw : Prop where
  valid {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
      {f : Starlight} {A : f.S.Request} {p s F G} {i : (f.S.theme I).Pad U}
      {c : Seal.Mode} {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
      [AllLengths N] {κ : TFun N f.K} {h : (f.years I).Hum κ} :
    Recognition f κ → Loop.Ringing U f.y p s A F G → Loop.Fits A F G i →
    ∀ {χ}, (h.pad c F i).Reprises U (f.accel c A F G i) χ →
      Counts f U F i.data c χ

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
