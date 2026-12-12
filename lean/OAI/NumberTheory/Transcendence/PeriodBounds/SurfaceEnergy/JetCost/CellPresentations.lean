module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Assumptions
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.RawLoss

/-!
# Interface of raw cells with the presentation ledger

For reading formulas (notably leak, graph lattices and jet outputs)
on small presentations.

The carrier of `Cell` itself need not have a lexical interpretation.
Here are laws on raw cells for connecting calculations with `Hall`
and `AmbientLattice`, at archimedean places.

Adapted using OAI.NumberTheory.Transcendence.Schanuel.Presentation (notably CellArrow) and OperatorBounds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open OAI.NumberTheory.Transcendence.Schanuel Presentation ThermalPrice ShiftedLattice Circuit
open scoped Matrix

variable {ι : Type} {b : ChargeScale ι}

abbrev cooled (X : ThermalReg b.climate) : Safe b.arch := X.toReg.safe b.arch

section
variable [OperatorBounds] {s : ι → Side} {p : ∀ i, Thermal (b.t i)}
local notation "F" => PriceSystem.arch b s p
local notation "Raw" => Cell (b.env s p)

section
variable {X : ThermalReg b.climate}

/-- Value in ambient ledger. -/
def label (x : Raw X) : Ground F X := x.val

def Printed (x : Raw X) : Prop := (label x).Good

def labelAt (x : Raw X) {d : Bulk ι} (k : b.Fits X.bulk d) : AmbientLattice F d X.toFrame :=
  (label x).rescale k

end

variable (s p)

structure LabelPresentation (X : ThermalReg b.climate) : Prop where
  eqVal (x : Hall F (cooled X)) : label x.toCell = x.val
  printed {x : Raw X} (h : Printed x) : ∃ a : Hall F (cooled X), a.toCell = x
  shift (x : Raw X) (r) : label (ShiftedLattice.shift x r) = ShiftedLattice.shift (label x) r
  order (x y : Raw X) : label x ≤ label y ↔ x ≤ y
  height (x : Raw X) : vol (label x) = liftH (vol x)
  own (x : Raw X) : labelAt x (b.fits_refl _) = label x
  atHeight (x : Raw X) {d} (k : b.Fits X.bulk d) :
    vol (labelAt x k) = liftH (vol x * b.ratio X.bulk d)

structure MatrixPresentation {X Y : ThermalReg b.climate} {M : PMat Y X}
    (hm : Easy X Y M) (x : Raw X) (y : Raw Y) : Prop where
  spilled : label (spill x y M) =
    (labelAt x hm.peer.fits).merge (label y) M
  cropped : label (crop x y M) =
    (label x).guardAlong (labelAt y hm.peer.back) M
  printed (hx : Printed x) (hy : Printed y) :
    Printed (spill x y M) ∧ Printed (crop x y M)

structure PushPresentation {X Y : ThermalReg b.climate} {M : PMat Y X} {x : Raw X} {y : Raw Y}
    (h : Pushes x y M) : Prop where
  pushed : label y = (labelAt x h.peer.fits).push _ M h.surj
  printed (hx : Printed x) : Printed y

structure SumPresentation {J : Type} [Fintype J]
    {Y : ThermalReg b.climate} {X : J → ThermalReg b.climate}
    {y : Raw Y} {x : ∀ j, Raw (X j)}
    {m : ∀ j, PMat Y (X j)}
    (h : Splice y x m) : Prop where
  /-- Characterization in ambient ledger with no restrictions on RHS candidate. -/
  cut (z : Ground F Y) : label y = z ↔
    ∀ j, let a := labelAt (x j) (h.cleave.peer j).fits
         a.Arrow z (m j) ∧ z.Arrow a (fun i => (m j i)ᴴ)
  printed (hx : ∀ j, Printed (x j)) : Printed y

structure CellPresentationRules : Prop where
  basic (X) : LabelPresentation s p X
  origin (X) : Printed (cellO (b.env s p) X)
  tensor {X Y} {x : Raw X} {y : Raw Y} (hx : Printed x) (hy : Printed y) :
    Printed (x ⊠ y)
  easy {X Y M} (hm : Easy X Y M) (x : Raw X) (y : Raw Y) :
    MatrixPresentation s p hm x y
  push {X Y M} {x : Raw X} {y : Raw Y} (h : Pushes x y M) : PushPresentation s p h
  splicing {J : Type} [Fintype J] {Y} {X : J → ThermalReg b.climate}
    {m} (h : Cleave Y X m) (x : ∀ j, Raw (X j)) :
    Splice (splice Y x m) x m
  spliced {J : Type} [Fintype J] {Y} {X : J → ThermalReg b.climate}
    {y : Raw Y} {x : ∀ j, Raw (X j)} {m} (h : Splice y x m) :
    SumPresentation s p h
  striplets {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    (X D : ThermalReg b.climate) : Cleave (reel X D J) (fun _ : J => X ◇ D) (striplet X D)
  film {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {X} {x : J → Raw X} (hx : ∀ j, Printed (x j)) (D) :
    Printed (JetCost.film D x)

end

/-- Reader from raw cells to the logical ledger calculus. -/
def Heads : Prop := OperatorBounds ∧ ∀ [OperatorBounds] {ι : Type} {b : ChargeScale ι}
  (s : ι → Side) (p : ∀ i, Thermal (b.t i)), CellPresentationRules s p

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
