module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Schedule
public import OAI.NumberTheory.Langlands.FundamentalCurve.WindowEquiv

/-! Intrinsic comparison target. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open ArithmeticIntersections Arith Multiplicative

namespace Carriage

variable {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
  {W : WireClass B.R} {U : B.R.wires.Sub} (D : Carriage T W U)
variable {B' : Base} [B'.R.NeutralTensor] [B'.Valid] {T' : Tower B'} [T'.Valid]
  {W' : WireClass B'.R} {U' : B'.R.wires.Sub} (E : Carriage T' W' U')

variable (F : TFun (W.journal U).R.C (W'.journal U').R.C)

/-- Coherent equivalence preserving rank and degree. Intertwining
time-flow: on objects up to isomorphism, using some based lifts.
These lifts should induce the right translation of cuts. One pair for
each time suffices; no coherence or continuity assumption. -/
structure Alignment (_D : Carriage T W U) (_E : Carriage T' W' U')
    (F : TFun (W.journal U).R.C (W'.journal U').R.C) : Prop extends WindowEquiv F where
  aligns (t : ℝ) : ∃ i j, W.Rolls T U (ofAdd t,1) i ∧ W'.Rolls T' U' (ofAdd t,1) j ∧
    ∀ X, Nonempty (IsoA (F (i.c X)) (j.c (F X)))

/-- The induced homeomorphism on points matches loci and
lengths; local lengths match (total at rational compact place). -/
structure Agreement (a : D.Alignment E F) : Prop where
  locus (v x) : a.points x ∈ W.locus U v ↔ x ∈ W'.locus U' v
  length {v x} : x ∈ W'.locus U' v → ∀ X s,
    W.length U v (a.points x) X s = W'.length U' v x (F X) s
  total (v X) : W.localLength U v X = W'.localLength U' v (F X)

end Carriage

class HaveIntrinsic : Prop where
  comparison
    {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
    {W : WireClass B.R} {U : B.R.wires.Sub} (D : Carriage T W U)
    {B' : Base} [B'.R.NeutralTensor] [B'.Valid] {T' : Tower B'} [T'.Valid]
    {W' : WireClass B'.R} {U' : B'.R.wires.Sub} (E : Carriage T' W' U')
    (F : TFun (W.journal U).R.C (W'.journal U').R.C)
    (a : D.Alignment E F) :
      D.Ready → D.H.Normal → IsOpen (D.H : Set T.K) →
      E.Ready → E.H.Normal → IsOpen (E.H : Set T'.K) →
      D.Agreement E F a

end OAI.NumberTheory.Langlands.FundamentalCurve
