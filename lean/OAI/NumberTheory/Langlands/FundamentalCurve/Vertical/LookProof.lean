module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralObj.NeutralLattice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Look
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good.Verify
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.NearHinge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.GammaReal
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.KernelBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.SatPairCyl
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.WatchBound
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good.Estimate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Near
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.WatchPigment

/-!
# Centered observation lemmas
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}
    [B.Valid] [T.Valid] [SecondCountableTopology T.K] [ActiveTapeAPI]
    (A : T.Atlas) [A.Valid] [A.Unit] {w : ℝ}
    (e : T.Active y) [e.Valid]

variable (v : T.Z) (hw : 0 < w)
    [DeviationAPI] [FocusSlopeAPI] [e.R.Ambient]

omit [A.Unit] in
theorem look_gamma {X} (p : (T.prod J).pred X)
    (hr : (e.F.bundle X).Rational (e.cut (T.actAt y v p))) :
    Look A e v hw ((e.F.bundle X).sat (e.cut (T.actAt y v p))) (A.Γ y hw.le p) := by
  have hp := A.Γ_const y hw.le p
  refine ⟨hp, (e.source_good A).obs_sat hw (e.focus_le A le_rfl)
    (e.neutral_bundle X) hr ((e.clear₂_iff _).mpr hp) ?_⟩
  intro ε he
  refine eventually_focus ?_ A w
  filter_upwards [(A.le_Γ y hw.le p _).mp le_rfl ε he] with f hf
  have g := hf v
  rw [← e.gap_cut₂, Atlas.hatch,e.cut₂_sup,e.cut₂_cyl,e.cut₂_lcyl,e.cut_kernel,
    sup_comm] at g
  rw [Profile.mass_right]
  exact g

theorem looks_of : Looks A e v hw := by
  have hl : (A.label.source.focusing w v).NeBot :=
    KernelSource.CanFocus.neBot A.isTape.source_good.canFocus hw v
  refine ⟨hl, ?_, look_gamma A e v hw, ?_⟩
  · intro X U p h
    have g := (e.source_good A).obs_bound hw (e.focus_le A le_rfl) h.obs
    rw [le_div_iff₀' (scale_pos v), show (e.atlas A).label.source.mult = 1 from A.mult,
      one_mul, e.rk_sat₂ h.const] at g
    exact g
  · intro d _ hd f X
    refine watches_mask d A hw.le _ _ _ (fun i => ?_)
    have hp := A.kernel_const i.2 hw.le (f i)
    refine ⟨(T.const y).cyl X hp, ?_⟩
    have g := near_hinge A hd i.2 hw (f i)
    rw [e.sat₂_cyl X hp]
    have hx := (e.neutral_bundle X).obj
    exact (e.source_good A).obs_near_at hw (e.focus_le A le_rfl)
      hx (g.neutral.tRight hx) (g.nearCage (e.neutral_bundle X))
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
