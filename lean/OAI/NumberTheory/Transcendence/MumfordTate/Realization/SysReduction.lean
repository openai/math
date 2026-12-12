module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Source
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysFacts
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.WeightReduction
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchPure
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysBase

/-! # Geometric systems reduced to smooth cells -/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate
open Groups

variable [RealizationKit] {pp : Deep.PP} [SysFacts pp] {K : IntermediateField ℚ ℂ}
  {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n}

namespace GeometricAt

private theorem weightInput [Geo.Mixed] (hK : K ≤ qbar) :
    (sysRule pp K).WeightInput RI.hod (tateSys.base bot_le) where
  natural := sysRule_natural pp hK
  tate := GeometricAt.base (geometric_tateSys pp) bot_le
  action := tateSys_tateAction
  exhausts hx := (GeometricAt.isMHS hx).exhausts
  pure {_} _ _ {_ _ _ _} r := r.arch_pureWeight K

variable [FrameRule.Reduction]

theorem proper_source (hx : GeometricAt pp K X) (hK : K ≤ qbar) :
    (sysRule pp K).ProperSource (tateSys.base bot_le) X :=
  (FrameRule.Reduction.sources (sysRule_natural pp hK) (reads_tateSys pp hK .rat)).proper hx

theorem affine_source (hx : GeometricAt pp K X) (hK : K ≤ qbar) :
    (sysRule pp K).AffineSource (tateSys.base bot_le) X :=
  (FrameRule.Reduction.sources (sysRule_natural pp hK) (reads_tateSys pp hK .rat)).affine hx

variable [Geo.Mixed]

theorem pure_source (hx : GeometricAt pp K X) (hK : K ≤ qbar)
    {w} (hw : X.PureWeight RI.hod w) :
    (sysRule pp K).PureSource (tateSys.base bot_le) w X :=
  (weightInput hK).pure_source (hx.proper_source hK) hw

theorem goodWeights (hx : GeometricAt pp K X) (hK : K ≤ qbar) :
    X.GoodWeights RI.hod :=
  ⟨hx.isMHS, ((weightInput hK).weights (hx.proper_source hK)).isSub_W⟩

end GeometricAt

namespace Geometric

variable [FrameRule.Reduction] [NumberField K]

theorem proper_source (hx : Geometric pp K X) :
    (sysRule pp K).ProperSource (tateSys.base bot_le) X :=
  GeometricAt.proper_source hx (nf_le_qbar K)

theorem affine_source (hx : Geometric pp K X) :
    (sysRule pp K).AffineSource (tateSys.base bot_le) X :=
  GeometricAt.affine_source hx (nf_le_qbar K)

variable [Geo.Mixed]

theorem pure_source (hx : Geometric pp K X) {w} (hw : X.PureWeight RI.hod w) :
    (sysRule pp K).PureSource (tateSys.base bot_le) w X :=
  GeometricAt.pure_source hx (nf_le_qbar K) hw

theorem goodWeights (hx : Geometric pp K X) : X.GoodWeights RI.hod :=
  GeometricAt.goodWeights hx (nf_le_qbar K)

end Geometric
end OAI.NumberTheory.Transcendence.MumfordTate
