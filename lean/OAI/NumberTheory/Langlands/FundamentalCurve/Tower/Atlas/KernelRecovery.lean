module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Recover
public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Insertion
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Sections
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.KernelBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts

/-!
# Recovery exactly at rational kernels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup
open scoped Ac

open scoped Topology

variable [LevelSourceAPI] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K]
    {J I : Type} [Finite J] {y : J} {e : T.Active y} [e.Valid]
    {U : UFrame I} {p : Passage U (fun _ => B.R) e.R}
    {z : I → J → T.Z}

namespace Atlas

variable (d : Diagonal p e.m)
    (A : T.Atlas) [A.Valid] {w : ℝ} (hw : 0 ≤ w)

theorem recover_active (f : Profile T.K)
    (h : (e.F.bundle (A.wire hw)).Rational (e.cut (A.kernel y hw f))) :
    (d.bridge (A.tape.T w)).Recover (fun _ => A.label.kernel w f)
      (e.cut (A.kernel y hw f)) ∧ (A.tape.T w).Rational (A.label.kernel w f) := by
  rw [A.kernel_axis,e.axis] at h ⊢
  have he := d.strong.d (A.tape.T w) (A.label.kernel w f)
  change (e.m.bundle (A.tape.T w)).Rational
    (e.m.g.sub (A.label.kernel w f)) at h
  refine ⟨⟨d.cut _ _,h, ?_⟩,?_⟩
  · erw [he]
    exact tendsto_const_nhds
  · rw [← Bundle.d_ne_bot, ← he]
    exact Bundle.d_ne_bot.mpr h

variable {d}

omit [e.Valid] in
theorem samples_cut (hd : e.Reads z d) (j : J) (E : Profile T.K) :
    (d.bridge (A.tape.T w)).Cut
      (fun i => A.label.kernel w (E.right (z i j)))
      (e.cut (A.kernel j hw E)) := by
  rw [A.kernel_axis]
  have h i : A.label.kernel w (E.right (z i j)) =
      (T.D.action.act (z i j) (A.unaryKernel hw E)).val := by
    refine (A.isTape.eval_kernel hw E (z i j)).symm.trans ?_
    exact T.D.eval_incl (z i j) (A.unaryKernel hw E)
  rw [funext h]
  exact hd.axis j (A.unaryKernel hw E)

theorem recover_passive [TowerCompletionAPI] (hd : e.Reads z d)
    (j : J) (hz : Tendsto (fun i => (z i j).1.toAdd) U.f atBot)
    (E : Profile T.K) (he : (A.tape.T w).Rational (A.label.kernel w E)) :
    (d.bridge (A.tape.T w)).Recover
      (fun i => A.label.kernel w (E.right (z i j)))
      (e.cut (A.kernel j hw E)) := by
  let c := ((A.tape.T w).d (A.label.kernel w E)).toReal
  have hc : (c : EReal) = (A.tape.T w).d (A.label.kernel w E) :=
    EReal.coe_toReal (Bundle.d_ne_top _ _) (Bundle.d_ne_bot.mpr he)
  have sc (i) : ((scale (z i j) * c : ℝ) : EReal) =
      (A.tape.T w).d (A.label.kernel w (E.right (z i j))) := by
    rw [EReal.coe_mul,hc,← A.isTape.eval_kernel hw E]
    exact (T.complete.scales _ (A.isTape.mem_kernel hw E)).symm
  have ht : Tendsto (fun i => (A.tape.T w).d (A.label.kernel w (E.right (z i j))))
      U.f (𝓝 0) := by
    rw [← funext sc, ← EReal.coe_zero]
    exact EReal.tendsto_coe.mpr (by
      simpa using! (Real.tendsto_exp_atBot.comp hz).mul_const c)
  have k := A.samples_cut hw hd j E
  have ht' : (e.m.bundle (A.tape.T w)).d (e.cut (A.kernel j hw E)) = 0 :=
    le_antisymm ((e.neutral_bundle (A.wire hw)).nonpos _) (k.upper ht)
  exact ⟨k, Bundle.d_ne_bot.mp (by rw [ht']; exact EReal.zero_ne_bot),
    by rw [ht']; exact ht⟩

end Atlas

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
