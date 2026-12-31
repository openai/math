module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Shadow
public import OAI.NumberTheory.Langlands.LatticeModifications.BP.Credit
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.TwinLights
public import OAI.NumberTheory.Langlands.Stock.Inert

/-!
# Shared width prism

Numeric kernel for overlap of a paid and bare pairing, on the X side.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

set_option backward.isDefEq.lazyProjDelta false

open Emission Supply PIT Lab DG
open scoped Ac


/-- As in Port.Good. -/
abbrev Orb.Shift {C D : TriCat.{0}} (f : AF C.ac D.ac) :=
  ∀ X j, Nonempty (IsoA (f (C.pack (C.shift X j)))
    (D.pack (D.shift (D.unpack (f (C.pack X))) j)))

variable {I : Type} [Serre.Available.{0}] [Db.Law]
  {f : Starlight} {U : UFrame I} {F : Face} {m : f.records I}
  {c : Seal.Mode} {t : XP.Narrow (f.years I)} {a : ℚ}
local notation "X₀" => f.bare U F m c
local notation "X₁" => f.paid U F m c t a


variable (A : StarFinder f U F m c) (B : MoonFinder f U F m c t a)
  (r : Lens B.focus)
  (left : (f.bare U F m c).Scope)
  (right : (f.paid U F m c t a).Scope)


/-- A duet at the zero-yaw boundary. The wall arrows are invertible there. -/
structure Glint where
  d : ℕ
  x : Qty
  v : Qty
  duet : Duet f U F m c t a d x 0 v
  plate : Plate d 0
  safe : duet.bare.SafeOn left plate
  safe' : duet.paid.SafeOn right plate
  δ (n : plate.Point) :
    IsoA (A.lens.wire ((duet.bare.band A.lens safe).tile n))
      (r.wire ((duet.paid.band r safe').tile n))
  inverse (n : plate.Point) : (δ n).inv = duet.wall A B r safe safe' n
  z : F → ℂ

namespace Glint

variable {A B r left right}
    (g : Glint A B r left right)

/-- Bare band (price `z`, plate budget). -/
abbrev band := g.duet.bare.band A.lens g.safe

/-- Paid band (no price assertion). -/
abbrev band' := g.duet.paid.band r g.safe'

abbrev price := (X₀).venue.P.price g.z

/-- Overlap atom in the bare hall. -/
abbrev tile := g.band.tile

/-- Overlap atom in the paid hall. -/
abbrev tile' := g.band'.tile

theorem width (n) : (g.tile n).w = (g.tile' n).w :=
  (g.duet.bare.width _).trans (g.duet.width _).symm

theorem fee (n) : (g.tile' n).fee = 0 :=
  g.duet.fee _

structure Fits : Prop where
  tube : g.z ∈ F.cone.tube
  height : ∃ h : ℚ, 0 < h ∧ g.plate.Ready h ∧ g.z = g.duet.bare.price h
  band : g.band.Fits g.plate.budget g.price

end Glint

/-- Data from which to make twin ports. -/
structure Orb extends Glint A B r left right where
  mid : TriCat.{0}
  priceMid : Price mid
  old : AF (X₀).C.ac mid.ac
  new : AF (X₁).C.ac mid.ac

namespace Orb

variable {A B r left right}
    (o : Orb A B r left right)

structure Good : Prop where
  fits : o.Fits
  old_shift : Shift o.old
  new_shift : Shift o.new
  lights : ∃ (E' : Ac.{0}) (_ : Abel E') (_ : Measured E')
    (ext : AF (f.E U) E'),
    ext.Scales 1 ∧
    TwinLights (A.lens.album left) (r.album right) o.tile o.tile'
      o.old o.new ext o.plate.budget o.priceMid (fun n => (f.see U).iso (o.δ n))
  balance {w k} {χ : (X₀).C → ℂ} :
    BP.Credit c (XP.railPath F) (t.gadget U F a m c) (some w) k χ →
    ∃ μ : o.mid → ℝ, (IsCharge μ ∧ ∃ L, ∀ Z, |μ Z| ≤ L * o.priceMid.mass Z) ∧
      (∀ Z, μ (o.old Z) = (χ Z).re) ∧
      (∀ Z, μ (o.new Z) = (w ((X₁).venue.P.χ Z)).re)

end Orb

/-- Making the orb on given scopes. -/
class OrbAPI : Prop where
  get {I : Type} [Serre.Available.{0}] [Db.Law]
    {f : Starlight} {U : UFrame I} {F : Face} {m : f.records I}
    {c : Seal.Mode} {t : XP.Narrow (f.years I)} {a : ℚ}
    (A : StarFinder f U F m c) (B : MoonFinder f U F m c t a) (r : Lens B.focus)
    {left : (f.bare U F m c).Scope} {right : (f.paid U F m c t a).Scope} {p s} :
    f.W.Inert → t.Backed U F a m p s →
    left.Open → right.Open → (∃ x, right.Allows x 0) →
    ∃ o : Orb A B r left right, o.Good

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

