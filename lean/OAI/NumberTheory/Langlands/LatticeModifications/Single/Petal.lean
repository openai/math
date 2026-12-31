module

public import OAI.NumberTheory.Langlands.LatticeModifications.Single.Active
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Auctioneer
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.Bivouac

/-!
# Shape-restricted authentication cache

Vary the shape of one or both axes of a bare chamber. Settlement facts
*independent* of pricing/kinetic assumptions such as Admission,
wages of charges at common prices, etc. Era specialization uses
Y on the left (t.fx), X on the right (t.fy).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Single

open PIT Supply Emission Cuisine Tide Stereo Filter

open DG Pair Pair.Illum Exchange.Borealis

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} [Serre.Available.{0}]

structure Stall (f : Starlight) (U : UFrame I) (Z : Type) where
  m : f.records I
  t : Twin
  σ : Strait t
  c : Seal.Mode
  p : (f.years I).Buttons
  s : ℕ → ℕ
  r : Recipe U (f.lamp m) Z
  fee : Qty → Z → ℝ

namespace Stall
variable {f : Starlight} {U : UFrame I} {Z : Type} (S : Stall f U Z)

abbrev cut (F G : Face) : Stall f U Z :=
  { S with t := bud S.t F G, σ := wings S.σ F G }

variable [Db.Law]

abbrev left (F : Face) (e : Spool f U) :=
  Bare e F S.m S.c (wing S.σ.left F).Wide

abbrev right (G : Face) (e : Spool f U) :=
  Bare e G S.m S.c (wing S.σ.right G).Wide

abbrev bank (_ : Stall f U Z) : Pair.Bank (f.A U) :=
  Pair.stepBank U _

abbrev deal {e : Spool f U} {F G} (x : S.left F e) (y : S.right G e) :=
  auction S.r (fun q _ _ => S.fee q)
    x.mount x.lens x.isOpen y.mount y.lens y.isOpen

variable [GeneralizedBooleanAlgebra Z]

/-- Single-shape credentials. -/
structure Stock : Prop where
  inert : f.W.Inert
  sound : S.σ.Sound
  up : S.c.up
  ready : Ready U S.p S.s S.t S.m
  active : Tide.Active S.σ S.m S.r
  high : Async (S.m.station U S.t.face) S.t S.r S.σ.Wide
  good : S.r.Good (S.m.station U S.t.face) S.σ.Wide S.fee
  punch : Punch S.t U S.m S.r S.σ.Wide

structure PetalCache : Prop extends S.Stock where
  stock {F G} : Petal S.σ.left F → Petal S.σ.right G → (S.cut F G).Stock
  leftDay {F} : Petal S.σ.left F → Daytime f U F S.m S.c S.s
  rightDay {G} : Petal S.σ.right G → Daytime f U G S.m S.c S.s
  left {F} : Petal S.σ.left F → ∀ e, Nonempty (S.left F e)
  right {G} : Petal S.σ.right G → ∀ e, Nonempty (S.right G e)
  plays {F G} : Petal S.σ.left F → Petal S.σ.right G →
    ∀ {e} (x : S.left F e) (y : S.right G e), (S.deal x y).Plays S.bank

end Stall

class PetalAPI : Prop where
  bloom {I : Type} [Serre.Available.{0}] [Db.Law]
    {f : Starlight} {U : UFrame I} {Z : Type} [GeneralizedBooleanAlgebra Z]
    {S : Stall f U Z} : S.Stock → S.PetalCache

end OAI.NumberTheory.Langlands.LatticeModifications.Single
