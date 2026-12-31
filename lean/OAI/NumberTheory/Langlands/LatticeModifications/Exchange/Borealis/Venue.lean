module

public import OAI.NumberTheory.Langlands.LatticeModifications.GaugeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.Bivouac

/-!
# Station venues

In Currency we pair from explicit gauges. The ordinary and paid actors of
an Exchange each furnish a Venue, usable for minting gauges (also after
shrinking the pocket, also after batching).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis

open DG Emission Supply PIT Pair Pair.Illum
open scoped Ac

set_option autoImplicit false

variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}
variable {e : Spool f U} {F : Face} {m : f.records I} {c : Seal.Mode}
variable {t : XP.Narrow (f.years I)} {a : ℚ} {wide : Qty → Prop} {pose : Qty → ℚ → Prop}

abbrev Bare.venue (x : Bare e F m c wide) : Currency.Venue.{0} e.toEcho.d (f.zone U) :=
  { cat := x.hall.cat
    peel := e.shared.peel
    ix := x.Eye
    stage := x.setup.stage }

abbrev Paid.venue (x : Paid e F m c t a pose) : Currency.Venue.{0} e.toEcho.d (f.zone U) :=
  { cat := x.hall.cat
    peel := e.shared.peel
    ix := x.Eye
    stage := x.setup.stage }

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis
