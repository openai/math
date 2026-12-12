module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Box
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.Speed

/-!
# Grid recursion

The meet/join comparator construction of *Arithmetic estimates* §G8 and *p-adic Schanuel*.

We orient the inputs in increasing-first-index order along the antidiagonal,
per the *p-adic Schanuel* usage. ("appropriate output" in *Arithmetic estimates* doesn't specify an order.)
`Recipe` says that every instance of the recursion is followed, even
at growing indices beyond the fixed square of the theorem.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Grid

open LimitStates

variable [Digit] {α : Type} {B : Batch α} {t : Therm}

/-- Exact recursion with choice of comparator. `normal = false` for the ordinary
comparator, `true` for normalized. `z` is the weight of the initial layer. -/
structure Recurs (normal : Bool) (z : ℤ) (x : ℤ → ComplexBandFamily B t Unit)
    (W : Square B t) : Prop where
  line (i) : total i = z → W.raw i = x i.1
  down (i) : total i < z →
    W.raw i = fun k => Vec.down normal (W.raw (i + (0,1)) k) (W.raw (i + (1,0)) k)
  up (i) : z < total i →
    W.raw i = fun k => Vec.up normal (W.raw (i - (1,0)) k) (W.raw (i - (0,1)) k)

/-- *Arithmetic estimates* §G8 recursion starting at weight one. -/
abbrev Recipe (normal : Bool) (x : ℤ → ComplexBandFamily B t Unit) (W : Square B t) :=
  Recurs normal 1 x W

end OAI.NumberTheory.Transcendence.PeriodBounds.Grid
