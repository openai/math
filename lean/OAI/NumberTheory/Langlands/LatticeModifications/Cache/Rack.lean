module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Nick
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Tariff

/-!
# Cache rack
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache

open _root_.CategoryTheory DG

/-- Two-way coupon datum.

No validity implicit. In particular `T` may carry junk for non-positive
packets; comparisons refer to packets above an explicit threshold. -/
structure Rack (M : Type) (X Y : DGCat.{0}) {ι κ : Type} (U : Test ι) (V : Test κ) where
  S : Nick M X (U.Rep Y)
  T : V.Packet → Nick M X X

namespace Rack

variable {M : Type} {X Y C : DGCat.{0}}
variable {ι κ : Type} {U : Test ι} {V : Test κ}
variable (r : Rack M X Y U V)

/-- Static activation at x. -/
@[instance_reducible]
def SAt (x : U.Packet) : Nick M X Y :=
  r.S.post (U.atPacket _ x).enh

/-- Along an arbitrary shape (e.g., p.arm for eligible pencil p). -/
@[instance_reducible]
def SOn {K : Shape} (α : Diag K U.T) : Nick M X (K ⤇ Y) :=
  r.S.post (α.pre _).enh

/-- Read `S` against `T` at y, using the given coefficient instruments. -/
def Sync (i : X ⟶ U.Rep C) (j : Y ⟶ V.Rep C) (y : V.Packet) : Prop :=
  Nonempty ((r.T y).post i.rep ≅
    r.S.post (((j ≫ (V.atPacket _ y).arr).rep).post _))

end Rack

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
