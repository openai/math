module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak.Ringing
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Mill
public import OAI.NumberTheory.Langlands.FundamentalCurve.Short
import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.FarExact
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.Sunset
import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic

/-!
The two far axes agree on a strict value in short duration at a fixed aperture:
after shifting the still input by z, compare with the value from the moving
axis. The diagonal residues agree.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak

open Level TimeGroup Filter _root_.Topology ArithmeticIntersections
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]

namespace Ringing

variable [RankQuotients.{0}] {γ : Ultrafilter (Scene T)} (h : Ringing T γ)

include h

private theorem hear_gap {X} (p q : Pins T X) (z : T.Z) (s : ℝ) :
    Tendsto (fun i : Scene T =>
      let w := (scenePt i).read (i.duration z * s)
      gap (w.sp (aperture T (z / i.jump) p)) (w.sp (aperture T (z / i.jump) q)) / i.duration z)
      γ (𝓝 (gap ((T.diagRead true false z s).sp (both T p))
        ((T.diagRead true false z s).sp (both T q)))) := by
  refine ((h z s (.cut p) (fun _ : Unit => 0)).sub
    (h z s (.inf (.cut p) (.cut q)) (fun _ : Unit => 0))).congr ?_
  intro i
  rw [← sub_div]; rfl

variable [(roof T).CompactLaws] [(roof T).CompactReadLaws] [(roof T).Day]
  [(roof T).CoreScores]
  {X Y : B.R.NG} {f : Mor X Y} (hf : (roof T).wires.Strict f)

include hf

theorem unary (diag : T.DiagLaws true false) :
    (roof T).wires.score.Short γ (fun z _ => (roof T).wires.score.tr z f) := by
  intro z ε he
  let p := (roof T).panel f
  let q := T.D.action.act z p
  have matchFar : WinRead.Matches (T.diagRead true false z) (T.axis true p) (T.axis false q) := by
    have t := (diag.tangent z).matches' (T.axis true p)
    rw [diag.residue_axis] at t
    exact t
  obtain ⟨c, hc, cmp⟩ := (eventually_mem_nhdsWithin.and
    (matchFar.eventually (gt_mem_nhds he))).exists
  change 0 < c at hc
  have close := (h.hear_gap (true, p) (false, q) z c).eventually
    (gt_mem_nhds ((RankPP.gap_le_dist ..).trans_lt ((div_lt_iff₀ hc).mp cmp)))
  have small : ∀ᶠ v in 𝓝[>] (0 : ℝ), v ≤ c :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hc)
  filter_upwards [tendsto_fst.eventually close, tendsto_snd.eventually small] with ⟨i, s⟩ cmp hs
  have hi := i.duration_pos z
  let read := (scenePt i).read (i.duration z * c)
  change gap (read.sp (T.D.action.act (z / i.jump) ((roof T).panel f)))
    (read.sp (T.D.action.act z ((roof T).panel f))) / i.duration z < ε * c at cmp
  erw [← panel_tr hf.rat, ← panel_tr hf.rat,
    (scenePt i).glass_gap (hf.tr _) (hf.tr _) (mul_pos hi hc).le] at cmp
  replace cmp := (div_lt_iff₀ hi).mp cmp
  rw [show ε * c * i.duration z = i.duration z * c * ε by ring] at cmp
  exact ((roof T).wires.score.q_mono (((hf.tr _).sub (hf.tr _)).strictAt _)
    (mul_le_mul_of_nonneg_left hs hi.le)).trans_lt ((mul_lt_mul_iff_right₀ (mul_pos hi hc)).mp cmp)

omit hf in
theorem short [(roof T).ground.LambdaRules] [(roof T).ground.Geometry]
    (diag : T.DiagLaws true false) (escape : γ.toFilter ≤ Ground.Far.escape (roof T).ground) :
    (roof T).denoms.HasShort γ where
  escape := escape
  unary hf := h.unary hf diag
  exactD hd z := by
    have hp := ((roof T).isDenominator hd).profile
    have far := Ground.eventually_far_exact (s:={z}) isCompact_singleton hp
    exact (far.filter_mono escape).mono fun i hi =>
      (hi z rfl).trans (ENNReal.ofReal_mul (i.duration_pos z).le).symm

end Ringing
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak
