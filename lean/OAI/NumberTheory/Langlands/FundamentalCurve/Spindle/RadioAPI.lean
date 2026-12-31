module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.FlatHub
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Mixes.Mixer
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Program
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Radio
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Board

/-!
# Radio seam

Program → Mixer and Radio
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open ArithmeticIntersections Var
open scoped Ac

class RadioAPI : Prop where
  realize {M : ModeAlg} {R T L : Arith} [R.Full] [T.Full] [L.Compatible] [L.Complete]
    [Serre.Available.{0}] {G : Type} [Group G] [TopologicalSpace G] [T2Space G]
    {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
    {J : Type} {V : UFrame J} [V.CI]
    {s : Arith.Map T L} {D : R.wires.SubRightAct (TimeGroup G)}
    {b : Rack N V R} {r : Rig M b} {H : r.stage.Horizons}
    {π : TimeGroup G → M.Mat}
    [Booth r.stage] (_ : Program s D r H π) :
    Mixes H ∧
    ∀ {Λ I : Type} (U : UFrame I) [U.CI] {z : I → Raw V R}
      (e : Negative r.stage z Λ) (band : ∀ i, (e.tray i).Band),
      (∀ i, (e.tray i).Valid) → (∀ i, len (Raw V R) (z i) = 1) →
      ∃ (Y : Clear (double U V) R) (p : Print U e (amber (double U V) R Y)),
        p.hub = flatHub U V R.G ∧ (∀ i, Fits (e.tray i) (p.G i)) ∧
        (Tuned U e.tray band p.G H →
          ∃ k : Cabinet D M Y, Radio p k band H (gain π) (fun _ _ => b.IsClear))

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
