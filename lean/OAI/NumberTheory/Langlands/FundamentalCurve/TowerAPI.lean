module

public import OAI.NumberTheory.Langlands.LevelAPI
public import OAI.NumberTheory.Langlands.ScalarQuotient
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.System
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid

/-!
# Tower completion API

Also state consequences at arbitrary (stage or full) level.
No second countability hypothesis.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections TimeGroup

namespace Tower

/-- The completion theorem at T. -/
structure Complete {B : Base} [B.R.NeutralTensor] (T : Tower B) : Prop where
  completedBy : T.CompletedBy T.D
  quotient (q : LieQuotient T.K) :
    T.D.QuotientAction (T.motion q).D (map q.proj).toMonoidHom
  complete : T.D.sub.sys.Complete
  continuous : T.D.IsContinuous
  attained : T.D.sub.sys.Attained
  scales : T.D.ScalesDegree
  dense : T.D.sub.CodesDense

end Tower

class TowerCompletionAPI : Prop where
  complete {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid] :
    T.Complete

/-- Composite level + completion API. -/
class TowerAPI : Prop extends LevelAPI, TowerCompletionAPI

namespace Tower

variable {B : Base} [B.Valid] [B.R.NeutralTensor]
  {T : Tower B} [T.Valid] [TowerCompletionAPI]

theorem complete (T : Tower B) [T.Valid] : T.Complete :=
  TowerCompletionAPI.complete T

namespace Level

theorem quotient (L : T.Level) :
    T.D.QuotientAction L.D (map L.proj).toMonoidHom := by
  cases L with
  | full => exact .id _
  | lie q => exact T.complete.quotient q

theorem quotient_of_le {L M : T.Level} (h : L ≤ M) :
    M.D.QuotientAction L.D (map (projOfLE h)).toMonoidHom := by
  apply M.quotient.cancel
  have e : (map (projOfLE h)).toMonoidHom.comp (map M.proj).toMonoidHom =
      (map L.proj).toMonoidHom :=
    DFunLike.ext _ _ fun z => Prod.ext rfl (projOfLE_proj h z.2)
  rw [e]
  exact L.quotient

theorem sub_le {L M : T.Level} (h : L ≤ M) :
    L.D.sub ≤ M.D.sub :=
  (quotient_of_le h).sub_le

theorem attained [LevelAttainmentAPI] (L : T.Level) : L.D.sub.sys.Attained := by
  cases L with
  | full => exact T.complete.attained
  | lie q => exact (Valid.level q).attained

variable [LevelCoverAPI]

theorem complete (L : T.Level) : L.D.sub.sys.Complete := by
  cases L with
  | full => exact T.complete.complete
  | lie q => exact (Valid.level q).cover.complete

theorem continuous (L : T.Level) : L.D.IsContinuous := by
  cases L with
  | full => exact T.complete.continuous
  | lie q => exact (Valid.level q).cover.continuous

theorem scales (L : T.Level) : L.D.ScalesDegree := by
  cases L with
  | full => exact T.complete.scales
  | lie q => exact (Valid.level q).cover.scales

theorem dense (L : T.Level) : L.D.sub.CodesDense := by
  cases L with
  | full => exact T.complete.dense
  | lie q => exact (Valid.level q).cover.dense

end Level

theorem Proj.quotient [TransitionAPI]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G] {m : PrimeMotion B.P G}
    {f : T.Z →ₜ* TimeGroup G} (hf : T.Proj m f) (hm : m.IsLevel) :
    T.D.QuotientAction m.D f.toMonoidHom := by
  obtain ⟨q, u, hu, rfl⟩ := hf
  exact (T.complete.quotient q).trans (hu.quotient (Valid.level q) hm)

variable [LevelCoverAPI]

theorem quotient_scalar (T : Tower B) [T.Valid] :
    T.D.QuotientAction B.D scalar.toMonoidHom :=
  ((T.complete.quotient ⊥).scalar_iff (.map _) _).mpr
    (Valid.level ⊥).cover.quotient_scalar

theorem Level.quotient_scalar (L : T.Level) :
    L.D.QuotientAction B.D scalar.toMonoidHom :=
  (L.quotient.scalar_iff (.map _) _).mp T.quotient_scalar

theorem Level.fix_fiber (L : T.Level) : L.D.fiber.fix Set.univ = B.D.sub :=
  L.quotient_scalar.fix_fiber

omit [LevelCoverAPI] in
theorem Level.fix_kernel (L : T.Level) : T.D.fiber.fix L.kernel = L.D.sub := by
  rw [← L.ker_proj]
  exact (L.quotient.fiber (.map _)).fix_ker

end Tower
end OAI.NumberTheory.Langlands.FundamentalCurve
