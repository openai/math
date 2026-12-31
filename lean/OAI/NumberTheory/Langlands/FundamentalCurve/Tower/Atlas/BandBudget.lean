module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.KernelBudget
public import OAI.NumberTheory.Langlands.FundamentalCurve.JetFullAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeTrivial
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PostKernel

/-!
# Affine energy gives the collision budget
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup
open scoped Ac

namespace Atlas

variable {B : Base} [B.Valid] [B.R.Ambient]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    (A : T.Atlas) [A.Valid] (b : Box (1/50))

theorem band_firm [JetLevelAPI] : Jet.Firm A.label b.profile := by
  let q : LieQuotient T.K := ⊥
  have g := A.isTape.lie q
  have h := A.isTape.firm_pull_lie (g.label.regular_profile g.tape b)
  rwa [Box.pull_profile] at h

variable {w : ℝ}

omit [B.Valid] [SecondCountableTopology T.K] in
theorem band_rat (hw : 0 ≤ w) :
    (A.tape.T w).Rational (A.label.kernel w b.profile) :=
  (A.isTape.label.regular_profile A.isTape.tape b).kernel_rat A.isTape.label A.isTape.tape hw

variable [LevelSourceAPI] [KernelAPI] [GammaAPI] [ActiveAPI] [JetLevelAPI]
    {J : Type} [Finite J] {i y : J} (e : T.Active y) [e.Valid] [e.R.Coherent]

theorem band_budget (hi : i ≠ y) (hw : 0 ≤ w) (hb : b.mass + b.mass < w) :
    let U := e.F.bundle (A.wire hw)
    let M := (U.sat (e.cut (A.kernel i hw b.profile)) ⊔
              U.sat (e.cut (A.kernel y hw b.profile))).quot
    e.R.rk M = 0 ∧ e.R.deg M = A.tape.mult * b.moment * b.mass := by
  obtain ⟨hr,hd⟩ := A.budget (x := b.profile) (u := b.profile) hw e hi
    ⟨_,b.inside_lsc,b.ae_inside⟩ (by rw [Box.mass_profile]; exact hb.le)
    (A.band_rat b hw)
  refine ⟨hr, hd.trans ?_⟩
  rw [(A.band_firm b).affine, Box.moment_profile,sub_sub_cancel,Box.mass_profile]
  · rwa [Box.mass_profile,lt_sub_iff_add_lt]
  · rw [Box.mass_profile]; linarith [b.mass_pos]

end Atlas
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
