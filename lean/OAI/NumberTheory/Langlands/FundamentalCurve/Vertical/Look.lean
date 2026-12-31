module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.AxisRead
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Dark
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Paint
public import OAI.NumberTheory.Langlands.FundamentalCurve.SurfaceHinge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Watches.Watch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Focus

/-!
# Centered observations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}

variable (A : T.Atlas) [A.Valid] (e : T.Active y) (v : T.Z) {w : ℝ} (hw : 0 < w)

abbrev Look {X : B.R.N} := e.Watches (X := X) A (A.label.source.focusing w v) hw.le

structure Looks : Prop where
  live : (A.label.source.focusing w v).NeBot
  bound {X : B.R.N} {U p} (h : Look A e v hw (X := X) U p) :
    scale v * rk p ≤ e.R.capacity (w * scale v) U.obj
  gamma {X} (p : (T.prod J).pred X)
    (hr : (e.F.bundle X).Rational (e.cut (T.actAt y v p))) :
    Look A e v hw ((e.F.bundle X).sat (e.cut (T.actAt y v p))) (A.Γ y hw.le p)
  mask {d : e.Diagonal} [d.Good] (hd : d.Hinged v)
    (f : Paint T y) (X : B.R.N) :
    Look A e v hw ((e.F.bundle X).dark (pigment d (fun i => hinge v (f i))))
      ((T.prod J).ten.cyl X (mask A hw.le f))

class LookAPI : Prop where
  looks {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] {J : Type} [Finite J] {y : J}
    (A : T.Atlas) [A.Valid] [A.Unit] (e : T.Active y) [e.Valid] (v : T.Z)
    {w} (hw : 0 < w) : Looks A e v hw

export LookAPI (looks)


end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
