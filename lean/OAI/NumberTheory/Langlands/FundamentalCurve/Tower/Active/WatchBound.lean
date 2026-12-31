module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Watches.Watch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.PenaltyActiveFocus
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PenaltyAPI

/-!
# Capacity estimate for product observations
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active

open ArithmeticIntersections Arith Filter
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {J : Type} [Finite J] {y : J} {X Y : B.R.N}
    (e : T.Active y)
    (A : T.Atlas) [A.Valid] (F : Filter (Profile T.K)) {w : ℝ} (hw : 0 ≤ w)
    {S S' : Sb (e.F.bundle X).obj} {p p' : (T.prod J).pred (A.wire hw ⊗ₒ X)}

variable [ActiveTapeAPI] [B.Valid] [T.Valid] [SecondCountableTopology T.K] [e.Valid]

variable {F}

omit [T.Valid] in
theorem focus_le {z : T.Z} (hF : F ≤ A.label.source.focusing w z) :
    F ≤ (e.atlas A).label.source.focusing w z := by
  rwa [e.focusing_atlas]

variable [PenaltyAPI] [e.R.Ambient]

theorem penalty (hw : 0 < w) (hF : F ≤ A.label.source.focusing w 1) :
    (e.atlas A).label.source.PenaltyLaws F w :=
  (e.source_good A).penalty hw (e.focus_le A hF)

variable {e A hw} in
theorem Watches.bound [F.NeBot] (h : e.Watches A F hw S p)
    (hwpos : 0 < w) (hF : F ≤ A.label.source.focusing w 1) :
    rk p ≤ A.tape.mult * e.R.capacity w S.obj := by
  rw [← e.rk_sat₂ h.const]
  exact (e.penalty A hwpos hF).bound h.obs

variable {hw} in
theorem watches_of_near
    (hwpos : 0 < w) (hF : F ≤ A.label.source.focusing w 1)
    (hp : (T.const y).mem p)
    (h : (e.atlas A).label.source.NearCage F w S (e.sat₂ p)) :
    e.Watches A F hw S p :=
  ⟨hp, (e.penalty A hwpos hF).near (e.neutral_bundle X).obj (e.neutral_sat₂ hp) h⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active
