module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Levy
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ExactJoin
import OAI.NumberTheory.Langlands.RankMono.RankMonoExact
import OAI.NumberTheory.Langlands.LovaszConcave
import OAI.NumberTheory.Langlands.ERealIntegral
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Subadditivity under exact specialization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith _root_.MeasureTheory

namespace Period

variable {R : Arith} [Excess R] {A : R.Bundle} {v : R.Place} {T : ℝ} [v.canSpec.Good]
  (p : Period v T)


include p

private def negDue (n : A.Neutral) : Degree (wCut v T A) where
  toFun X := ↑(-dueMin v T A X)
  bot := by simp [p.dueMin_bot n]
  top_ne_bot := EReal.coe_ne_bot _
  bounded := ⟨0, fun X => EReal.coe_le_coe_iff.mpr <| neg_nonpos.mpr (p.dueMin_nonneg n X)⟩
  supermod X Y := by
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [p.dueMin_sort n X Y]
  usc := (EReal.continuous_coe_iff.mpr (p.continuous_dueMin n).neg).upperSemicontinuous

variable [Complete R]

private lemma neutral_negDue (n : A.Neutral) : (p.negDue n).Neutral :=
  ⟨fun X => EReal.coe_nonpos.mpr (neg_nonpos.mpr (p.dueMin_nonneg n X)),
    by change (↑(-dueMin v T A ⊤) : EReal) = _; simp [p.dueMin_top n]⟩

variable [Coherent R]

private lemma lovasz_map (n : A.Neutral) {F : Score A.Cut} (h : F.Bounded) :
    (p.negDue n).lovasz ((v.canSpec.spMono (-T) 0 A).mapScore F) =
      ↑(-levy v T A F) := by
  rw [Degree.lovasz]
  simp_rw [funext ((p.neutral_negDue n).layer_eq _)]
  change eIntegral volume (fun t => ↑(-dueMin v T A (sp v T A (F.ge t)))) = _
  rw [eIntegral_coe (p.integrable_levy n h.l2.l1).fun_neg, integral_neg]
  rfl

/-- The levy is subadditive on a pair with exact join specialization. -/
lemma levy_add (n : A.Neutral) {F G : Score A.Cut} (f : F.Bounded) (g : G.Bounded)
    (h : Joint v T A F G) :
    levy v T A (F + G) ≤ levy v T A F + levy v T A G := by
  rw [← neg_le_neg_iff, neg_add, ← EReal.coe_le_coe_iff, EReal.coe_add,
    ← p.lovasz_map n f, ← p.lovasz_map n g, ← p.lovasz_map n (f.add g)]
  let s := v.canSpec.spMono (-T) 0 A
  rw [s.mapScore_add (fun a b => ExactJoin.inf_iff.mp (h a b))]
  have mono : Monotone s.mapScore := s.monotone_mapScore
  have mb {F : Score A.Cut} (hf : F.Bounded) : (s.mapScore F).Bounded := by
    obtain ⟨a,b,z,w⟩ := hf
    exact ⟨a, b, by simpa using mono z, by simpa using mono w⟩
  exact Degree.lovasz_superadd _ (mb f) (mb g)

end Period
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
