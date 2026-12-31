module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.Bivouac
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Auction
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Scene
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Future

/-!
# The deal of a stationary exchange

With the Y-slot on the left, X-slot on the right, use the bare
stars (no premium). The recipe furnishes all the kernels.
Value each at the slot-pair fee times the area of the offset mask.

Allow also a variant area prescription (useful when localizing
to a patch in offset space).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false

open DG
open scoped Ac
open ArithmeticIntersections Arith Supply Solo Pair Pair.Illum Exchange Exchange.Borealis

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}
variable [Reamp.{0}] [Serre.Available.{0}] {I : Type}
variable [Db.Law]

namespace Station

variable {U : UFrame I} (H : Station W U)

abbrev spool := Spool H.star U

abbrev X (c : Seal.Mode) (e : H.spool) :=
  Bare e H.F H.recd c H.σ.right.Wide

abbrev Y (c : Seal.Mode) (e : H.spool) :=
  Bare e H.G H.recd c H.σ.left.Wide

variable {c : Seal.Mode} {e : H.spool}

abbrev fee := H.P.fee H.t H.θ 1

def dealAt (area : Anchor.Plaque S → ℝ) (y : H.Y c e) (x : H.X c e) :
    Deal y.hall x.hall (Anchor.Plaque S) :=
  Pair.Illum.auction H.recipe (fun w _ _ Ω => area Ω * H.fee w)
    y.mount y.lens y.isOpen x.mount x.lens x.isOpen

abbrev deal (y : H.Y c e) (x : H.X c e) :=
  H.dealAt Anchor.area y x

abbrev bank : Bank (H.star.A U) := H.star.bank U

end Station
end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
