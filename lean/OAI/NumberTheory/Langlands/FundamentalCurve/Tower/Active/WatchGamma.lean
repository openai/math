module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.WatchBound
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.AxisRead
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.PenaltySection
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.GammaReal

/-!
# Product observations via axis sections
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

theorem watches_Γ [KernelAPI]
    (hw : 0 < w) (hF : F ≤ A.label.source.focusing w 1)
    (p : (T.prod J).pred X) (hr : (e.F.bundle X).Rational (e.cut p)) :
    e.Watches A F hw.le ((e.F.bundle X).sat (e.cut p)) (A.Γ y hw.le p) := by
  refine ⟨A.Γ_const y hw.le p, ?_⟩
  rw [sat₂, e.cut₂_Γ]
  exact (e.source_good A).obs_sections hw (e.focus_le A hF) (e.core p) hr

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active
