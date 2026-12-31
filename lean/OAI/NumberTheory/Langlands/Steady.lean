module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak.Boat.Safe
import OAI.NumberTheory.Langlands.FundamentalCurve.Stability

/-!
Stable legs of a mixed comparison. The combination of a moving and a
fixed leg, viewed from χ through the window at y for time d.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

theorem RawPP.IsFn.seq_invoice {C : Ac} {S : RankPP C} {X Y Z : C}
    (R : S.pred (bip X Y)) {Q : S.pred (bip Y Z)} (h : S.IsFn Q) (epi : S.ran Q = ⊤) :
    gap ⊤ (S.ran (S.seq R Q)) ≤ gap ⊤ (S.ran R ⊔ S.ker Q) := by
  rw [← S.image_top Q] at epi
  rw [← S.image_top (S.seq R Q), S.image_seq, S.image_top, ← epi, h.gap_image_eq]
  apply gap_anti_right
  refine sup_le (h.image_gc.le_u_l _) ?_
  rw [← S.mulVal_rev, ← S.image_bot]
  exact S.image_mono _ bot_le

namespace FundamentalCurve.Tower.Level.CompactPt

open ArithmeticIntersections
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
  [RankQuotients.{0}] {L : T.Level} [L.CompactLaws] [L.CompactReadLaws] (χ y : L.CompactPt)

abbrev forArc {X} (move : Bool) (p : L.unary.pred X) :=
  cond move p (χ.residue p)

abbrev mixed (d : ℝ) (move : Bool) : Obs L.unary.toRankPP (y.read d).toRankPP :=
  cond move (y.glass d) ((y.glass d).comp χ.gloss)


omit [SecondCountableTopology T.K] in section

theorem sp_forArc (d) (m) {X} (p : L.unary.pred X) :
    (y.read d).sp (χ.forArc m p) = (χ.mixed y d m).sp p := by cases m <;> rfl

theorem mixed_cyl (d) (m) (Y) {X} (p : L.unary.pred X) :
    (χ.mixed y d m).sp (L.unary.ten.cyl Y p) =
      (y.read d).ten.cyl Y ((χ.mixed y d m).sp p) := by
  rw [← sp_forArc, ← sp_forArc, ← (y.good_read d).sp_cyl]
  cases m
  · exact congrArg _ (χ.tangent_read.cyl Y p)
  · rfl

theorem mixed_scale (d) (m) :
    (χ.mixed y d m).scale = max d 0 := by
  cases m
  · exact mul_one _
  · rfl

end

variable [L.Day] {X Y Z : B.R.NG}

theorem mixed_fn (m) {f : Mor X Y} (hf : L.wires.Strict f) {d} (hd : 0 ≤ d) :
    (y.read d).IsFn ((χ.mixed y d m).sp (L.panel f)) := by
  cases m
  · let p := χ.residue (L.panel f)
    have h : L.unary.IsFn p := (χ.gloss_good hf).2
    have c := χ.tangent_read.mem (L.panel f)
    exact ⟨((y.tangent_read.lights d).sp_map bip.fst c).symm.trans
      ((congrArg _ h.1).trans (y.glass d).sp_top),
      ((y.tangent_read.lights d).sp_pre bip.inr c).symm.trans
        ((congrArg _ h.2).trans (y.glass d).sp_bot)⟩
  · exact (y.glass_good hf hd).2

variable [L.CoreScores]

theorem mixed_rank (m) {f : Mor X Y} {r} (hf : L.wires.score.Steady r f)
    {d} (hd : 0 ≤ d) :
    rk ((y.read d).ran ((χ.mixed y d m).sp (L.panel f))) = d * r := by
  cases m
  · have c := χ.tangent_read.mem (L.panel f)
    let s := L.unary.ran (χ.residue (L.panel f))
    refine (congrArg rk ((y.tangent_read.lights d).sp_map bip.snd c).symm).trans
      (((y.good_read d).rk_sp s).trans ?_)
    unfold s
    rw [max_eq_left hd, χ.gloss_rank hf.strict, hf.q]
  · exact (y.glass_rank hf.strict hd).trans (by rw [hf.q])

theorem mixed_into (m) {f : Mor X Y} (hf : L.wires.FirmIn f)
    {d} (hd : 0 ≤ d) :
    (y.read d).ran ((χ.mixed y d m).sp (L.panel f)) =
      (χ.mixed y d m).sp (L.unary.ran (L.panel f)) := by
  apply eq_of_le_of_rk_ge
  · exact (χ.mixed y d m).le_sp_map ..
  rw [mixed_rank _ _ _ hf hd, Obs.rk_sp, mixed_scale, max_eq_left hd, ← house_mass]
  refine mul_le_mul_of_nonneg_left ?_ hd
  have h := L.unary.rk_ker_add_ran (L.panel f)
  rw [(panel_fn hf.strict.rat).rk_rel] at h
  exact le_trans (le_add_of_nonneg_left (L.unary.rk_nonneg _)) h.le


theorem mixed_onto (m) {f : Mor X Y} (hf : L.wires.FirmOut f)
    {d} (hd : 0 ≤ d) :
    (y.read d).ran ((χ.mixed y d m).sp (L.panel f)) = ⊤ := by
  apply eq_of_le_of_rk_ge le_top
  rw [mixed_rank _ _ _ hf hd, ← house_mass]
  have e := (χ.mixed y d m).rk_sp (⊤ : L.unary.pred (L.house Y))
  rw [mixed_scale, max_eq_left hd, (χ.mixed y d m).sp_top] at e
  exact e.le

theorem mixed_invoice (m n) {i : Mor X Y} (hi : L.wires.FirmIn i)
    {p : Mor Y Z} (hp : L.wires.FirmOut p) {d} (hd : 0 ≤ d) :
    gap ⊤ ((y.read d).ran ((y.read d).seq ((χ.mixed y d m).sp (L.panel i))
      ((χ.mixed y d n).sp (L.panel p)))) ≤
    gap ⊤ ((χ.mixed y d m).sp (L.unary.ran (L.panel i)) ⊔
      (χ.mixed y d n).sp (L.unary.ker (L.panel p))) := by
  have h := χ.mixed_fn y n hp.strict hd
  refine (h.seq_invoice _ (χ.mixed_onto y n hp hd)).trans (gap_anti_right ?_ _)
  rw [mixed_into _ _ _ hi hd]
  exact sup_le_sup le_rfl ((χ.mixed y d n).sp_pre_le ..)

end FundamentalCurve.Tower.Level.CompactPt
end OAI.NumberTheory.Langlands
