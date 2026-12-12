module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitTests

/-!
# Maxwell (*Arithmetic estimates* §E.6) — law statements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace StateSpace

class RMaxwellLaw : Prop where
  isClosed_RMaxwell [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      : IsClosed {x : StateSpace A t ι | x.RMaxwell}
  geoconvex_RMaxwell [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      : Geoconvex {x : StateSpace A t ι | x.RMaxwell}
  wClosed_RMaxwell [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      : WClosed {x : StateSpace A t ι | x.RMaxwell}
  RMaxwell_dial [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x : StateSpace A t ι} (hx : x.RMaxwell) (s : ℝ) :
    (x.dial s).RMaxwell
  RMaxwell_rebase [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x : StateSpace A t ι} (hx : x.RMaxwell)
      {t' : Therm} (h : t.width = t'.width) :
    (x.rebase t').RMaxwell
  RMaxwell_lowOut [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x y : StateSpace A t ι} (hx : x.RMaxwell) (hy : y.RMaxwell) :
    (x.lowOut y).RMaxwell
  RMaxwell_highOut [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x y : StateSpace A t ι} (hx : x.RMaxwell) (hy : y.RMaxwell) :
    (x.highOut y).RMaxwell
  RMaxwell_normalizedLow [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x y : StateSpace A t ι} (hx : x.RMaxwell) (hy : y.RMaxwell) :
    (x.normalizedLow y).RMaxwell
  RMaxwell_normalizedHigh [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x y : StateSpace A t ι} (hx : x.RMaxwell) (hy : y.RMaxwell) :
    (x.normalizedHigh y).RMaxwell
  RMaxwell_sliceLow [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x : StateSpace A t ι} (hx : x.RMaxwell) (s : t.Span) :
    (x.sliceLow s).RMaxwell
  RMaxwell_sliceHigh [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x : StateSpace A t ι} (hx : x.RMaxwell) (s : t.Span) :
    (x.sliceHigh s).RMaxwell

class RMaxwellTensorLaw : Prop where
  RMaxwell_reindex [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {x : StateSpace A t ι} (hx : x.RMaxwell) (e : ι ≃ κ) :
    (x.reindex e).RMaxwell
  RMaxwell_tensor [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {x : StateSpace A t ι} {y : StateSpace A t κ} (hx : x.RMaxwell) (hy : y.RMaxwell) :
    (x.tensor y).RMaxwell
  RMaxwell_pile [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {x : κ → StateSpace A t ι} (hx : ∀ i, (x i).RMaxwell) :
    (pile x).RMaxwell
  RMaxwell_gradeQ [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {x : StateSpace A t (ι ⊕ κ)} (hx : x.RMaxwell) :
    x.gradeQ.RMaxwell
  RMaxwell_gradeK [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {x : StateSpace A t (ι ⊕ κ)} (hx : x.RMaxwell) :
    x.gradeK.RMaxwell

class RMaxwellActLaw : Prop where
  RMaxwell_act [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {x : StateSpace A t ι} (hx : x.RMaxwell) {g : Matrix ι ι ℝ} (hg : g.det ≠ 0) :
    (x.act g).RMaxwell
  RMaxwell_neg [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {x : StateSpace A t ι} (hx : x.RMaxwell) :
    x.act (-1) = x
  RMaxwell_scalar [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {x : StateSpace A t ι} (hx : x.RMaxwell) {z : ℝ} (hz : z ≠ 0) :
    x.act (z • 1) = x.dial (Real.log ‖z‖)
  RMaxwell_pair [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {x : StateSpace A t ι} (hx : x.RMaxwell)
      (g : Matrix (Fin 2) (Fin 2) ℝ) (hg : star g * g = 1) :
    (x.tensor x).act (Matrix.fromBlocks (g 0 0 • 1) (g 0 1 • 1)
      (g 1 0 • 1) (g 1 1 • 1)) = x.tensor x

class MaxwellLaw : Prop where
  isClosed_Maxwell [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      : IsClosed {x : ComplexState A t ι | x.Maxwell}
  geoconvex_Maxwell [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      : Geoconvex {x : ComplexState A t ι | x.Maxwell}
  wClosed_Maxwell [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      : WClosed {x : ComplexState A t ι | x.Maxwell}
  Maxwell_dial [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x : ComplexState A t ι} (hx : x.Maxwell) (s : ℝ) :
    (x.dial s).Maxwell
  Maxwell_rebase [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x : ComplexState A t ι} (hx : x.Maxwell)
      {t' : Therm} (h : t.width = t'.width) :
    (x.rebase t').Maxwell
  Maxwell_lowOut [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x y : ComplexState A t ι} (hx : x.Maxwell) (hy : y.Maxwell) :
    (x.lowOut y).Maxwell
  Maxwell_highOut [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x y : ComplexState A t ι} (hx : x.Maxwell) (hy : y.Maxwell) :
    (x.highOut y).Maxwell
  Maxwell_normalizedLow [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x y : ComplexState A t ι} (hx : x.Maxwell) (hy : y.Maxwell) :
    (x.normalizedLow y).Maxwell
  Maxwell_normalizedHigh [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x y : ComplexState A t ι} (hx : x.Maxwell) (hy : y.Maxwell) :
    (x.normalizedHigh y).Maxwell
  Maxwell_sliceLow [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x : ComplexState A t ι} (hx : x.Maxwell) (s : t.Span) :
    (x.sliceLow s).Maxwell
  Maxwell_sliceHigh [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x : ComplexState A t ι} (hx : x.Maxwell) (s : t.Span) :
    (x.sliceHigh s).Maxwell

class MaxwellTensorLaw : Prop where
  Maxwell_creindex [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {x : ComplexState A t ι} (hx : x.Maxwell) (e : ι ≃ κ) :
    (x.creindex e).Maxwell
  Maxwell_ctensor [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {x : ComplexState A t ι} {y : ComplexState A t κ} (hx : x.Maxwell) (hy : y.Maxwell) :
    (x.ctensor y).Maxwell
  Maxwell_cpile [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {x : κ → ComplexState A t ι} (hx : ∀ i, (x i).Maxwell) :
    (cpile x).Maxwell
  Maxwell_cgradeQ [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {x : ComplexState A t (ι ⊕ κ)} (hx : x.Maxwell) :
    x.cgradeQ.Maxwell
  Maxwell_cgradeK [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {x : ComplexState A t (ι ⊕ κ)} (hx : x.Maxwell) :
    x.cgradeK.Maxwell

class MaxwellActLaw : Prop where
  Maxwell_label [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {x : ComplexState A t ι} (hx : x.Maxwell) {g : Matrix ι ι ℂ} (hg : g.det ≠ 0) :
    (x.label g).Maxwell
  Maxwell_neg [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {x : ComplexState A t ι} (hx : x.Maxwell) :
    x.label (-1) = x
  Maxwell_scalar [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {x : ComplexState A t ι} (hx : x.Maxwell) {z : ℂ} (hz : z ≠ 0) :
    x.label (z • 1) = x.dial (Real.log ‖z‖)
  Maxwell_pair [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {x : ComplexState A t ι} (hx : x.Maxwell)
      (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : star g * g = 1) :
    (x.ctensor x).label (Matrix.fromBlocks (g 0 0 • 1) (g 0 1 • 1)
      (g 1 0 • 1) (g 1 1 • 1)) = x.ctensor x
  Maxwell_wire [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {x : ComplexState A t ι} (hx : x.Maxwell)
      {g : Matrix ι ι ℂ} (hg : g.det ≠ 0) :
    (x.wire g).Maxwell
  Maxwell_wire_scalar [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {x : ComplexState A t ι} (hx : x.Maxwell) {z : ℂ} (hz : z ≠ 0) :
    x.wire (z • 1) = x.dial (-Real.log ‖z‖)

class MaxwellBridgeLaw : Prop where
  RMaxwell_toComplex [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x : StateSpace A t ι} (hx : x.RMaxwell) :
    x.toComplex.Maxwell
  Maxwell_real [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x : ComplexState A t ι} (hx : x.Maxwell) :
    x.RMaxwell

export RMaxwellLaw (isClosed_RMaxwell geoconvex_RMaxwell wClosed_RMaxwell RMaxwell_dial
  RMaxwell_rebase RMaxwell_lowOut RMaxwell_highOut RMaxwell_normalizedLow
  RMaxwell_normalizedHigh RMaxwell_sliceLow RMaxwell_sliceHigh)
export RMaxwellTensorLaw (RMaxwell_reindex RMaxwell_tensor RMaxwell_pile RMaxwell_gradeQ
  RMaxwell_gradeK)
export RMaxwellActLaw (RMaxwell_act RMaxwell_neg RMaxwell_scalar RMaxwell_pair)
export MaxwellLaw (isClosed_Maxwell geoconvex_Maxwell wClosed_Maxwell Maxwell_dial
  Maxwell_rebase Maxwell_lowOut Maxwell_highOut Maxwell_normalizedLow Maxwell_normalizedHigh
  Maxwell_sliceLow Maxwell_sliceHigh)
export MaxwellTensorLaw (Maxwell_creindex Maxwell_ctensor Maxwell_cpile Maxwell_cgradeQ
  Maxwell_cgradeK)
export MaxwellActLaw (Maxwell_label Maxwell_neg Maxwell_scalar Maxwell_pair Maxwell_wire
  Maxwell_wire_scalar)
export MaxwellBridgeLaw (RMaxwell_toComplex Maxwell_real)

alias RMaxwell.dial := RMaxwell_dial
alias RMaxwell.rebase := RMaxwell_rebase
alias RMaxwell.lowOut := RMaxwell_lowOut
alias RMaxwell.highOut := RMaxwell_highOut
alias RMaxwell.normalizedLow := RMaxwell_normalizedLow
alias RMaxwell.normalizedHigh := RMaxwell_normalizedHigh
alias RMaxwell.sliceLow := RMaxwell_sliceLow
alias RMaxwell.sliceHigh := RMaxwell_sliceHigh
alias RMaxwell.reindex := RMaxwell_reindex
alias RMaxwell.tensor := RMaxwell_tensor
alias RMaxwell.pile := RMaxwell_pile
alias RMaxwell.gradeQ := RMaxwell_gradeQ
alias RMaxwell.gradeK := RMaxwell_gradeK
alias RMaxwell.act := RMaxwell_act
alias RMaxwell.neg := RMaxwell_neg
alias RMaxwell.scalar := RMaxwell_scalar
alias RMaxwell.pair := RMaxwell_pair
alias Maxwell.dial := Maxwell_dial
alias Maxwell.rebase := Maxwell_rebase
alias Maxwell.lowOut := Maxwell_lowOut
alias Maxwell.highOut := Maxwell_highOut
alias Maxwell.normalizedLow := Maxwell_normalizedLow
alias Maxwell.normalizedHigh := Maxwell_normalizedHigh
alias Maxwell.sliceLow := Maxwell_sliceLow
alias Maxwell.sliceHigh := Maxwell_sliceHigh
alias Maxwell.creindex := Maxwell_creindex
alias Maxwell.ctensor := Maxwell_ctensor
alias Maxwell.cpile := Maxwell_cpile
alias Maxwell.cgradeQ := Maxwell_cgradeQ
alias Maxwell.cgradeK := Maxwell_cgradeK
alias Maxwell.label := Maxwell_label
alias Maxwell.neg := Maxwell_neg
alias Maxwell.scalar := Maxwell_scalar
alias Maxwell.pair := Maxwell_pair
alias Maxwell.wire := Maxwell_wire
alias Maxwell.wire_scalar := Maxwell_wire_scalar
alias RMaxwell.toComplex := RMaxwell_toComplex
alias Maxwell.real := Maxwell_real

class MaxwellFacts : Prop where
  rMaxwellLaw : RMaxwellLaw
  rMaxwellTensorLaw : RMaxwellTensorLaw
  rMaxwellActLaw : RMaxwellActLaw
  maxwellLaw : MaxwellLaw
  maxwellTensorLaw : MaxwellTensorLaw
  maxwellActLaw : MaxwellActLaw
  maxwellBridgeLaw : MaxwellBridgeLaw

attribute [instance] MaxwellFacts.rMaxwellLaw MaxwellFacts.rMaxwellTensorLaw
  MaxwellFacts.rMaxwellActLaw MaxwellFacts.maxwellLaw MaxwellFacts.maxwellTensorLaw
  MaxwellFacts.maxwellActLaw MaxwellFacts.maxwellBridgeLaw

end StateSpace
end OAI.NumberTheory.Transcendence.PeriodBounds
