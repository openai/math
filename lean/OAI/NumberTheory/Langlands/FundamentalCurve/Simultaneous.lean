module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.IsTape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tensor

/-!
# Simultaneous markings on all-prime tapes of arbitrary bandwidth
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac

open ArithmeticIntersections


namespace Tower

variable {B : Base} {T : Tower B} {L : ℝ} {t : Tape B.P L}

/-- Simultaneous marking. -/
structure Simultaneous (T : Tower B) (l : t.Label T.K) : Prop where
  uses : t.uses = Set.univ
  tape : t.Valid
  full : t.Full
  label : l.Valid
  phase (q : LieQuotient T.K) : (l.post q.proj).Phase (T.motion q)

theorem Simultaneous.isTape [T.Valid] {l : t.Label T.K} (hl : T.Simultaneous l) :
    (Level.full (T := T)).IsTape l :=
  ⟨hl.tape, hl.full, hl.label,
    fun q => ⟨T.motion q, Valid.level q, T.proj_motion q, hl.phase q⟩⟩

theorem Atlas.simultaneous_iff (A : T.Atlas) :
    T.Simultaneous A.label ↔ A.Valid :=
  ⟨fun h => ⟨h.uses, h.tape, h.full, h.label, h.phase⟩,
    fun h => ⟨h.uses, h.tape, h.full, h.label, h.phase⟩⟩

end Tower

/-- Can amplify any full valid all-prime tape for a simultaneous marking.
Original labels stay available by amplification;
no equality with the new labels is assumed (P2). -/
class HaveSimultaneous : Prop where
  amplify {B : Base} [B.Valid] (T : Tower B) [T.Valid]
    {L : ℝ} (t : Tape B.P L) (ht : t.Valid) (hf : t.Full) (hu : t.uses = Set.univ) :
    ∃ C : B.R.Bundle, C.Neutral ∧ C.rank = 1 ∧
      ∃ l : (t.amplify C).Label T.K, T.Simultaneous l

end OAI.NumberTheory.Langlands.FundamentalCurve
