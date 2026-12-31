module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.Bivouac
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Beamlet

/-!
# Pencil-grid choices at a bare station

Naming the operands in common.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tramline

open DG Emission Supply PIT Pair Pair.Illum Exchange.Borealis

variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}
variable {e : Spool f U} {F : Face} {m : f.records I} {c : Seal.Mode} {wide : Qty → Prop}

/-- Pencil-grid choice, on a specified bare slot `x`, pencil dimension `k`. -/
structure Boarding (x : Bare e F m c wide) (k : ℕ) where
  t : Beamlet x.O k
  p : Plate k 0
  safe : t.SafeOn x.scope p
  z : ℂ
  fee : F → ℂ

namespace Boarding

variable {x : Bare e F m c wide} {k : ℕ} (g : Boarding x k)

abbrev price := x.O.venue.P.price g.fee

abbrev band := g.t.band x.lens g.safe

abbrev tile (i : g.p.Point) : x.Eye := g.band.tile i

abbrev booth := x.setup.booth g.band g.p.budget g.price

abbrev station := g.booth.station

end Boarding
end OAI.NumberTheory.Langlands.LatticeModifications.Tramline
