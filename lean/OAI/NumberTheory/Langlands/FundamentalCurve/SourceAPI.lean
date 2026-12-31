module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.CoreAction

public import OAI.NumberTheory.Langlands.FundamentalCurve.FullSampleAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.IsTape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.KernelSection
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Source

/-!
# Kernel-source laws at every level
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac

open ArithmeticIntersections

open Tower

/-- Kernel-source laws for any level tape. -/
class LevelSourceAPI : Prop extends LevelSampleAPI where
  sample_valid {B : Base} [B.Valid] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    (L : T.Level) : L.sample.Valid 1
  sample_action {B : Base} [B.Valid] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    (L : T.Level) : L.sample.Action
  sep {B : Base} [B.Valid] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {r : ℝ} {t : Tape B.P r} {L : T.Level} {l : t.Label L.K} :
    L.IsTape l → l.Separation
  good {B : Base} [B.Valid] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {r : ℝ} {t : Tape B.P r} {L : T.Level} {l : t.Label L.K} :
    L.IsTape l → l.source.Good L.sample 1
  core_ker {B : Base} [B.Valid] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {r : ℝ} {t : Tape B.P r} {L : T.Level} {l : t.Label L.K}
    (hl : L.IsTape l) {w : ℝ} (hw : 0 ≤ w) (f : Profile L.K) :
    L.sample.Core (t.T w) (l.kernel w f) ∧
      ∀ z, L.sample.act (t.T w) z (l.kernel w f) = l.kernel w (f.right z)
  sections {B : Base} [B.Valid] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {r : ℝ} {t : Tape B.P r} {L M : T.Level} {l : t.Label M.K} (hl : M.IsTape l) (h : L ≤ M)
    (hl' : L.IsTape (l.post (Level.projOfLE h))) {w : ℝ} (hw : 0 ≤ w)
    {A : B.R.Bundle} {X : A.Cut} (hx : L.sample.Core A X) :
    (l.post (Level.projOfLE h)).source.sections L.sample w A X = l.source.sections M.sample w A X

/-- Tapes pass to Lie quotients. -/
class LevelPostAPI : Prop where
  post {B : Base} [B.Valid] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {r : ℝ} {t : Tape B.P r} {L M : T.Level} {l : t.Label M.K} (hl : M.IsTape l) (h : L ≤ M) :
    L.IsTape (l.post (Level.projOfLE h))

namespace Tower

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
  {r : ℝ} {t : Tape B.P r} {L M : T.Level} {l : t.Label M.K}

theorem Level.IsTape.post [LevelPostAPI] (hl : M.IsTape l) (h : L ≤ M) :
    L.IsTape (l.post (Level.projOfLE h)) :=
  LevelPostAPI.post hl h

variable [LevelSourceAPI] {w : ℝ} {A : B.R.Bundle} {X : A.Cut}

theorem Level.sample_valid (L : T.Level) : L.sample.Valid 1 := LevelSourceAPI.sample_valid L

theorem Level.sample_action (L : T.Level) : L.sample.Action := LevelSourceAPI.sample_action L

theorem Level.IsTape.separation (hl : M.IsTape l) : l.Separation :=
  LevelSourceAPI.sep hl

theorem Level.IsTape.source_good (hl : M.IsTape l) : l.source.Good M.sample 1 :=
  LevelSourceAPI.good hl

theorem Level.IsTape.sections_post [LevelPostAPI] (hl : M.IsTape l) (h : L ≤ M)
    (hw : 0 ≤ w) (hx : L.sample.Core A X) :
    (l.post (Level.projOfLE h)).source.sections L.sample w A X = l.source.sections M.sample w A X :=
  LevelSourceAPI.sections hl h (hl.post h) hw hx

/-- For a full-level tape, no quotient-phase theorem is needed. -/
theorem Level.IsTape.sections_proj {l : t.Label T.K} (hl : (Level.full (T := T)).IsTape l)
    (hw : 0 ≤ w) (hx : L.sample.Core A X) :
    (l.post L.proj).source.sections L.sample w A X = l.source.sections T.sample w A X := by
  cases L with
  | full => rfl
  | lie q => exact LevelSourceAPI.sections hl (Level.lie q).le_full (hl.lie q) hw hx

theorem Atlas.sections_proj (W : T.Atlas) [W.Valid]
    (hw : 0 ≤ w) (hx : L.sample.Core A X) :
    (W.proj L).source.sections L.sample w A X = W.label.source.sections T.sample w A X :=
  W.isTape.sections_proj hw hx

namespace Level

variable [B.R.NeutralTensor] {Y : B.R.N}

theorem mem_iff_core (L : T.Level) (p : B.R.wires.pred Y) :
    L.D.sub.mem p ↔ L.sample.Core (B.R.ofN Y) p := by
  rw [← L.sample_D]
  exact L.sample_action.D_mem p

theorem eval_eq_act (L : T.Level) (z : L.Z) (p : B.R.wires.pred Y) :
    L.D.eval z p = L.sample.act (B.R.ofN Y) z p := by
  rw [← L.sample_D]
  exact L.sample_action.D_eval z p

theorem IsTape.mem_kernel (hl : M.IsTape l) (hw : 0 ≤ w) (f : Profile M.K) :
    M.D.sub.mem (X := (hl.tape.neutral hw).inN) (l.kernel w f) :=
  (mem_iff_core ..).mpr (LevelSourceAPI.core_ker hl hw f).1

theorem IsTape.eval_kernel (hl : M.IsTape l) (hw : 0 ≤ w) (f : Profile M.K) (z : M.Z) :
    M.D.eval (X := (hl.tape.neutral hw).inN) z (l.kernel w f) = l.kernel w (f.right z) := by
  rw [eval_eq_act]
  exact (LevelSourceAPI.core_ker hl hw f).2 z

end Level
end Tower
end OAI.NumberTheory.Langlands.FundamentalCurve
