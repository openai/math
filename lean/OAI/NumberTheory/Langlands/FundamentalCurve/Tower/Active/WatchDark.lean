module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.WatchBound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.NearDark
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.SatPairCyl

/-!
# Product observations via darkening
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active

open ArithmeticIntersections Arith Filter
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {J : Type} [Finite J] {y : J} {X Y : B.R.N}
    (e : T.Active y)
    [ActiveTapeAPI] [B.Valid] [T.Valid] [SecondCountableTopology T.K] [e.Valid]
    (A : T.Atlas) [A.Valid] {F : Filter (Profile T.K)} {w : ℝ}
    [PenaltyAPI] [e.R.Ambient]

theorem watches_dark
    (hw : 0 < w) (hF : F ≤ A.label.source.focusing w 1)
    {u : e.R.UnitForm} {p : (T.prod J).pred (A.wire hw.le)}
    (hp : (T.const y).mem p)
    (h : (e.atlas A).label.source.NearDark F w u
      ((e.F.bundle (A.wire hw.le)).sat (e.cut p))) (X : B.R.N) :
    e.Watches A F hw.le ((e.F.bundle X).dark u) ((T.prod J).ten.cyl X p) := by
  refine ⟨(T.const y).cyl X hp, ?_⟩
  rw [e.sat₂_cyl X hp]
  exact h.obs (e.penalty A hw hF) (e.neutral_bundle X)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active
