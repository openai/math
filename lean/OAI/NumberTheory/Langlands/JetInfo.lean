module

public import OAI.NumberTheory.Langlands.FundamentalCurve.API
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade
import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.JetScalar
public import OAI.NumberTheory.Langlands.TensorScalar

/-!
# The jet of a short slot

Focused API for applying jet functors for profiles valid at all widths,
from profile 0 (so the grade is just the slot itself).
-/

public section

namespace OAI.NumberTheory.Langlands

open FundamentalCurve ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

theorem ArithmeticIntersections.Tape.Label.SlotOK.any_width {l : t.Label G} {f : Profile G} (hf : l.SlotOK 0 f) (w : ℝ) :
    l.SlotOK w f :=
  { hf with fits := Or.inr (hf.fits.resolve_left (not_lt_of_ge f.mass_nonneg)) }

namespace FundamentalCurve.HStage

variable [R.NeutralTensor] {W : WireClass R} (S T : HStage R W)

theorem SlotOK.any_width {l : t.Label G} {f : Profile G} {S : HStage R W} (hf : S.SlotOK l 0 f) (w : ℝ) :
    S.SlotOK l w f :=
  ⟨hf.toSlotOK.any_width _, hf.scope⟩

variable (l : t.Label G) (m : Sample P G) (w : ℝ) (f : Profile G)

local notation "J" => S.jet T l m w 0 f
local notation "D" => Slots.grade (T.slots l) w 0 f
local notation "D₀" => l.slots.slot w f

/-- API slice for jets with short slots. -/
structure JetInfo : Prop where
  slots : T.HasSlots l
  gok : (T.slots l).GOK w 0 f
  hasJet : S.HasJet T l m w 0 f
  grade_deg : (D).deg = (D₀).deg
  mult_pos : 0 < t.mult
  rank (Y) : T.H.rank ((J).g Y) = t.mult * f.mass * S.H.rank Y
  affine : (J).Affine (t.mult * f.moment) (D₀).deg
  scalar (a : Mor (tUnit W.N) (tUnit W.N)) (A : S.H.C) :
    (J).c.map (tScalar ((S.F.seq S.H.objT).mapUnit a) A) =
      tScalar ((T.F.seq T.H.objT).mapUnit a) ((J).c A)

variable {S T l m f}

theorem _root_.OAI.NumberTheory.Langlands.FundamentalCurve.SlotJetTheory.jetInfo
    (h : SlotJetTheory W l m) {c d : Bool} (hs : S.Horizontal m c)
    (ht : T.Valid d) (hle : c ≤ d)
    (hf : T.SlotOK l 0 f) :
    S.JetInfo T l m w f := by
  have g := h.jet hs ht hle
  have v := g.slots.valid
  have ok := v.toValid.gzero (hf.any_width w)
  have j := g.hasJet ok
  have e : (D).deg = (D₀).deg := by
    calc
      _ = ((T.slots l).slot w f).deg := T.H.deg_iso (v.inc_zero_isIso w f).iso
      _ = _ := (T.realize.deg_eq _).symm.trans (R.deg_iso (v.compare_iso ok.right).iso)
  exact
    { slots := g.slots
      gok := ok
      hasJet := j
      grade_deg := e
      mult_pos := v.mult_pos
      rank Y := by simpa [Profile.mass_zero] using j.valid.rank Y
      affine := by simpa only [Profile.moment_zero, sub_zero, e] using j.valid.affine
      scalar := j.scalar hs.toValid }

end FundamentalCurve.HStage
end OAI.NumberTheory.Langlands
