module

public import OAI.NumberTheory.RankCircuits.Harp.Carry
public import OAI.NumberTheory.RankCircuits.Dynamo.ToStrike
public import OAI.NumberTheory.RankCircuits.Dynamo.Stage
public import OAI.NumberTheory.RankCircuits.Bard.Gate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Crystal.Deck Tunnel Harp Dynamo Hearth

set_option synthInstance.maxSize 4096

/-- Estimated Moreau solution. -/
def Almost {g} {A : Arena g} {V : A.Obj} (v : ℝˢ) (J : Loss V) (X Y : V.Pt) : Prop :=
  ∀ Z, J Y + X.d Y ^ 2 / 2 ≤ₐ[v] J Z + X.d Z ^ 2 / 2

/-- Required output on a StageRow; spectral estimate. -/
def Click (z : Archive) [z.Ukulele] [z.Printer] : Prop :=
  ∀ {k : ℕˢ} {f c r t X}, RetireOK k →
    z.harp.Fired (.all k) z.seed (.burn f c) X → f.Has r t →
    z.harp.Touched k r t X →
    z.harp.pitchAt r t (Instrument.lash k) X =ₐ[2] 1 →
    ∀ {v T q}, Points z.E (QS 1400) r t v q (Instrument.lash k) → Priced T →
    let J := z.rowQuery r v T q
    let Y := z.harp.touch k r t X
    (J Y).val =ₐ[2] 1 ∧ Almost W (topS.res Zoom.delta • J) X Y ∧
      Almost W (topS.res pulseTime • J) X (z.harp.pulse r t (wick k) X)

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
