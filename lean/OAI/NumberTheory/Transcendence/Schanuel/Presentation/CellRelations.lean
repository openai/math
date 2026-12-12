module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Cell
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.BoundedInverse

/-!
# Arrows on the cell space

`Sends x y M`: x maps into y by M.
`Pushes x y M`: M surjective, y the image lattice.
`Pulls x y M`: M injective, x the pullback lattice.
Always the same argument order (as `Lat.Arrow`), M is in the direction x to y.
Always include `ComparableDims` (mutual dimension ratio bound).

Import `Basic` for universal properties; further modules for e.g.
existence of pushes for all x if the map satisfies `BoundedSurj`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

variable {ι : Type} [Sound] {W : Env ι} {X Y : ThermalReg W.thermalScale}

structure Sends (x : Cell W X) (y : Cell W Y) (M : Mats Y.toFrame X) : Prop where
  peer : ComparableDims W.thermalScale X Y
  arrow : (x.val.rescale peer.fits).Arrow y.val M

structure Pushes (x : Cell W X) (y : Cell W Y) (M : Mats Y.toFrame X) : Prop where
  peer : ComparableDims W.thermalScale X Y
  surj : ∀ i, Surj (M i)
  push : (x.val.rescale peer.fits).push Y.toFrame M surj = y.val

structure Pulls (x : Cell W X) (y : Cell W Y) (M : Mats Y.toFrame X) : Prop where
  peer : ComparableDims W.thermalScale X Y
  inj : ∀ i, Inj (M i)
  pull : (y.val.rescale peer.back).pull X.toFrame M inj = x.val
