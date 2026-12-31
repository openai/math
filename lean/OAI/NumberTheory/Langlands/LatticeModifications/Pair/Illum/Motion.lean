module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Crossing
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Flick
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Auction
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Slope

/-! # Two-stage unary motion -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open DG
variable {I : Type} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {U : UFrame I}

abbrev StarFinder.foot {F m c} (b : StarFinder f U F m c)
    {a : (f.bare U F m c).Scope} (i : a.Eye) :=
  b.focus.rootSlate i

namespace Crossing
variable (r : Crossing f U)

/-- A two-phase binary-compatible movement certificate:

* skates through old Swarm
* at an actual eye, climbs,
* skates through new Swarm.

In particular (under `Carries`) yields `UpTo` at `False`. -/
def Traverse (firm : Prop) (w : Qty)
    (a : r.A) (b : r.B) {s : r.left.Scope} {t : r.right.Scope}
    (i : s.Eye) (j : t.Eye)
    (δ : (a.foot i).Change (b.foot j)) :=
  ∃ k : r.left.all.Eye, k.w = w ∧
    ∃ α β, Slate.Skates r.F firm w (a.foot i) (a.foot k) α ∧
      Slate.UpTo r.G firm w (a.foot k) (b.foot j) β ∧
      δ = α.trans β

def Steps (firm : Prop) (p : Flick r.left r.right r.go) :=
  ∀ (a : r.A) (b : r.B) {s : r.left.Scope} {t : r.right.Scope}
    (i : s.Eye) (j : t.Eye) (w : Qty), i.w = w → j.w = w →
    ∃ δ, r.Traverse firm w a b i j δ ∧ p.Glow a.lens b.lens i j δ

end Crossing

class MotionLaw : Prop where
  entry {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}
    (r : Crossing f U) :
    ∃ p, r.Steps False p

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
