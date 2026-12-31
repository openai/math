module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Beam
public import OAI.NumberTheory.Langlands.LScalar
public import OAI.NumberTheory.Langlands.ED.Mix.MixKernel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
public import OAI.NumberTheory.Langlands.WireSys.Translate
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Level kernel control interface

Inputs from the mixed kernel and slot constructions. In particular at
full level one may choose a thin slot producing a Lie-level output.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open _root_.Topology ED ArithmeticIntersections Arith Level

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [Division]

namespace Level

variable {L M : T.Level}

/-- Transport by an additive map, then realize. -/
abbrev kernelVia (m : AddMap L.H M.H) (X : RelDiagram Unit L.H) : RelDiagram Unit B.R :=
  X.post (m.seq (M.horiz false).realize.toAddMap)

/-- Translate and realize. -/
abbrev kernelTr (X : RelDiagram Unit L.H) (z : L.Z) :=
  kernelVia (M := L) (L.D.translate false z).toAddMap X

end Level

variable (T)

local notation "F" => (Level.full : T.Level)

structure KernelControl : Prop where
  usc (L : T.Level) {neg} (t : Mix.Test neg)
      (X : RelDiagram Unit L.H) (Y : RelDiagram Unit B.R) :
    UpperSemicontinuous (fun z => t.degree (kernelTr X z) Y)
  thin {U} (hU : U ∈ 𝓝 (1 : (F).Z)) {ε : ℝ} (he : 0 < ε) :
    ∃ (q : LieQuotient T.K) (m : AddMap (F).H (lie q).H) (r c b : ℝ),
      Beam (F).scalarHom (lie q).scalarHom m r c b ∧ |c - 1| < ε ∧
      ∀ neg (t : Mix.Test neg) (X : RelDiagram Unit (F).H)
        (Y : RelDiagram Unit B.R) (u d : ℝ),
        (∀ z, t.rank (kernelTr X z) Y = u) →
        t.rank (kernelVia m X) Y = r*u →
        (∀ z ∈ U, t.degree (kernelTr X z) Y ≤ (d : EReal)) →
        t.degree (kernelVia m X) Y ≤ ↑(r * (u*b + d))
