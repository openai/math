module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Kit
public import OAI.NumberTheory.Langlands.ResolutionCoefficient
public import OAI.NumberTheory.Langlands.FundamentalCurve.RealizeGrade
public import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade

/-! # Coefficients in the slot functor -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Voucher

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G}
local notation "S" => m.D.sub.stage false
local notation "J" => m.atSlot false l

section
variable (m)

abbrev wc : TFun R.N m.H.B := (m.horiz false).F

abbrev down : BasedMap (wc m) R.nInclT := (m.horiz false).realize

end

namespace Kit

variable (k : Kit l m)
include k
variable {w : ℝ} {f : Profile G} (hf : l.SlotOK w f)

abbrev rd (hf : l.SlotOK w f) :=
  (k.stage.realizeGrade_iso (k.gok hf)).iso

abbrev slotInc (w f) :=
  (k.slots.toValid.inc_zero_isIso w f).iso

/-- Slot functor with its coefficient identification. -/
@[instance_reducible]
def slotBased (hf : l.SlotOK w f) :
    BasedAddMap (wc m).toAF (R.nInclT.coeff (l.slots.slot w f)) :=
  (k.jet hf).based.seq ((down m).toBasedTMap.coeff _ _
    ((k.rd hf).trans (k.slotInc w f)))

lemma plays : (k.slotBased hf).Plays (m.slotMover false l w f) := by
  have hb : (k.jet hf).based.Plays ((S).jetMover S l m.sample w 0 f) :=
    fun X Y => (k.mover hf).valid.base X Y
  exact hb.seq (down m).toBasedTMap _ ((k.rd hf).trans (k.slotInc w f))

lemma slot_cut {C : R.N} (Y : ((wc m).bundle C).Cut) :
    (k.slotBased hf).cut Y =
      l.seedJet m.sample w f (R.ofN C) ((down m).cut Y) := by
  rw [slotBased, BasedAddMap.seq_cut, BasedTMap.coeff_trans_cut]
  change ((R.ofN C).gen ◁ₐ
    (l.slots.grade w 0 f).map _ (k.slotInc w f).hom).push
    ((S).realizeGradeCut l w 0 f ((S).jetCut S l m.sample w 0 f Y)) = _
  rw [(k.jet hf).realize_cut]
  let e := (l.slots.grade w 0 f).mapIso _ (k.slotInc w f)
  exact ((IsoA.refl (R.ofN C).gen).tensor e).hom_epic.push_pull _

end Kit
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
