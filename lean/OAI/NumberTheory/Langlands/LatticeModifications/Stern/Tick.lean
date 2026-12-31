module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Carve

/-!
# Scalar realization on high packet readings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stern

open _root_.CategoryTheory DG Lab Probe Filter
open Supply PIT Emission Oriel
open scoped Ac

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} (U : UFrame I) (F : Face) (m : T.Records) (c : Seal.Mode)
  (w : (x.scene U F m).seed.Obj)

/-- Any sight of `w` as in `Oriel.RecordsAt`, including choice of valid receipts. -/
structure Eyed where
  Y : Mint (bare x U F m).studio.heart
  r : ℝ
  good : Y.Good r
  S : (bare x U F m).studio.Sightline F.cone c Y
  p : (bare x U F m).test.Packet
  live : (bare x U F m).roll.live w p
  ok : Ok U m (port U F m w p).box
  rcp : Receipts (x.machine m) (port U F m w p).box
  valid : rcp.Valid U

section
variable {U F m c w} (e : Eyed U F m c w)

abbrev Eyed.qty := (port U F m w e.p).tag.width
abbrev Eyed.seen := (bare x U F m).studio.seen F.cone c e.Y e.p
abbrev Eyed.vault := Oriel.vault U m e.ok
abbrev Eyed.mark := Oriel.mark U F m c e.Y e.S w e.p e.live e.ok

abbrev Eyed.scalar (τ : Scalars (x.lamp m)) :=
  (step x U).map e.vault e.vault (fun i => (τ i).app _)

end

/-- A scalar family has a single realization at the generated seed, read
on *all* high packets as that scalar on the literal vault. -/
def Tick (τ : Scalars (x.lamp m)) : Prop :=
  ∃ z : ((x.scene U F m).gen c).obj w ⟶ ((x.scene U F m).gen c).obj w,
    ∀ᶠ q in upper F, ∀ e : Eyed U F m c w, e.qty = q →
      e.seen.map z ≫ e.mark = e.mark ≫ e.Y.up.map (e.scalar τ)

end OAI.NumberTheory.Langlands.LatticeModifications.Stern
