module

public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
public import OAI.NumberTheory.Langlands.PortAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RubyFocus

/-!
# Ruby laws at every tower level
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape

open ArithmeticIntersections Filter

variable {B : Base} [B.R.Ambient] {T : Tower B}
    {r : ℝ} {t : Tape B.P r}
    [Jet.SetupAPI] [Jet.SlotAPI]

private theorem epic_lie {q : LieQuotient T.K} {l : t.Label q.G}
    (hl : (Level.lie q).IsTape l) {b : Box r} {w : ℝ} (h : b.mass < w) :
    (t.ev b w).Epic := by
  obtain ⟨_,_,_,hm⟩ := hl.compatible
  exact (hm.jetSetup.slotLaws hl.full).ev_epic h

variable {L : T.Level} {l : t.Label L.K}

theorem engaged (hl : L.IsTape l) : l.Engaged := by
  refine ⟨hl.tape, hl.label, fun {b w} h => ?_⟩
  cases L with
  | lie _ => exact epic_lie hl h
  | full => exact epic_lie (hl.lie ⊥) h

theorem rubyLaws [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    [KernelAPI] [LevelSourceAPI]
    (hl : L.IsTape l) {F : Filter (Profile L.K)} (hF : F ≤ l.source.focusing 1 1) :
    l.RubyLaws F 1 := by
  simpa using hl.engaged.rubyLaws hl.source_good hF

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape
