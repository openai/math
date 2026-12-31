module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationPhase

/-!
# A witness at a tower level; simultaneous tapes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

variable {B : Base} {T : Tower B} {r : ℝ} {t : Tape B.P r}

namespace Level

/-- Lie witness condition. -/
def Compatible (q : LieQuotient T.K) (l : t.Label q.G) : Prop :=
  ∃ m, m.IsLevel ∧ T.Proj m (TimeGroup.map q.proj) ∧ l.Phase m

/-- The label is a phase witness at this level. At Lie stages it may use a
different (compatible) choice of motion; at full level this is tested at
every Lie stage. -/
structure IsTape (L : T.Level) (l : t.Label L.K) : Prop where
  tape : t.Valid
  full : t.Full
  label : l.Valid
  compatible : (match (motive := (L : T.Level) → t.Label (K (T := T) L) → Prop) L with
    | .lie q => Compatible q
    | .full => fun l : t.Label T.K => ∀ q, Compatible q (l.post q.proj)) l

theorem isTape_lie {q : LieQuotient T.K} (l : t.Label q.G) :
    (lie q).IsTape l ↔ t.Full ∧ Compatible q l := by
  refine ⟨fun h => ⟨h.full, h.compatible⟩, fun ⟨hf,h⟩ => ?_⟩
  obtain ⟨_, _, _, hp⟩ := id h
  exact ⟨hp.tape, hf, hp.label, h⟩

theorem IsTape.lie {l : t.Label T.K} (hl : (Level.full (T := T)).IsTape l) (q : LieQuotient T.K) :
    (lie q).IsTape (l.post q.proj) :=
  (isTape_lie _).2 ⟨hl.full, hl.compatible q⟩

end Level

namespace Atlas

/-- Simultaneous marking of a tape with all-prime radices. -/
class Valid (A : T.Atlas) : Prop where
  uses : A.tape.uses = Set.univ
  tape : A.tape.Valid
  full : A.tape.Full
  label : A.label.Valid
  phase (q : LieQuotient T.K) : (A.proj (.lie q)).Phase (T.motion q)

variable (A : T.Atlas) [A.Valid]

theorem uses : A.tape.uses = Set.univ := Valid.uses

theorem tapeValid : A.tape.Valid := Valid.tape

theorem full : A.tape.Full := Valid.full

theorem labelValid : A.label.Valid := Valid.label

theorem phase (q : LieQuotient T.K) : (A.proj (.lie q)).Phase (T.motion q) := Valid.phase q

theorem isTape [T.Valid] : (Level.full (T := T)).IsTape A.label :=
  ⟨A.tapeValid, A.full, A.labelValid,
    fun q => ⟨T.motion q, Valid.level q, T.proj_motion q, A.phase q⟩⟩

theorem proj_isTape [T.Valid] (L : T.Level) : L.IsTape (A.proj L) := by
  cases L with
  | full => exact A.isTape
  | lie q => exact A.isTape.lie q

end Atlas

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
