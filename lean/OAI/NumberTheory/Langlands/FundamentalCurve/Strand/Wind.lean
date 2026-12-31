module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Fare
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Translate
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI

/-! Shorthand for translations. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand

open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}


abbrev gust (z : L.Z) := L.D.translate false z

lemma fare_realizer (L : T.Level) : Gauge.Fare (realizer L).c 1 :=
  Gauge.unitFare (realizer L).toMap

class Wind (L : T.Level) : Prop where
  law : L.D.TranslateLaw false

lemma horiz_valid [ResolutionAPI false] (L : T.Level) : (L.horiz false).Valid false :=
  ResolutionAPI.valid _ (by simp)

instance [B.Valid] [T.Valid] [TowerCompletionAPI] [LevelCoverAPI] [ResolutionAPI false]
    [BasedTestAPI] [BasedLiftAPI false] [BasedUniqueAPI] (L : T.Level) : Wind L :=
  ⟨L.scales.translate (horiz_valid L)⟩

variable [Wind L]

lemma rank_gust (z : L.Z) (X) : L.H.rank ((gust z).g X) = L.H.rank X :=
  (Wind.law (L := L)).rank z X

lemma fare_gust (z : L.Z) : Gauge.Fare (gust z).c z.scale :=
  Gauge.fare (gust z).toTMap (rank_gust z) fun X => by
    have h := (Wind.law (L := L)).affine z X
    rw [zero_mul, add_zero] at h
    exact h

lemma gust_one (X : L.H.C) : Nonempty (IsoA ((gust (1 : L.Z)).c X) X) :=
  ⟨(Wind.law (L := L)).one.some.c.app X⟩

lemma gust_pair (z w : L.Z) (X) : Nonempty (IsoA ((gust w).c ((gust z).c X)) ((gust (z*w)).c X)) :=
  ⟨((Wind.law (L := L)).seq z w).some.c.app X⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
