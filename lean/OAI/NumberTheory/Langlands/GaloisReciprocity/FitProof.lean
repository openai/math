module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Film
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMapArray
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.GearCases

/-!
# Array fit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Packet Blend TapeMap
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {T : ETape P L}

private theorem pos_case [Arith.NeutralTensor R] (k : Mat) [Nonempty (Idx k)]
    (h : T.Valid) : (T.array k).Valid := by
  refine ⟨(Gear.amp_rigid P (R.unit.array k) (ArrayIso.neutral R k)
    (ArrayIso.pos R k)).laws (t := T) ?_ (ArrayIso.pos R k) h.toLaws, h.places⟩
  refine {
    mult := ?_
    slot := fun _ _ => ArrayIso.ampIso k _
    tape := fun _ => ArrayIso.ampIso k _
    ev := by intros; apply Gear.send_eq; exact ArrayIso.carries ..
    res := by intros; apply Gear.send_eq; exact ArrayIso.carries ..
    radT := by intros; apply Gear.send_eq; exact ArrayIso.carries ..
    radS := by intros; apply Gear.send_eq; exact ArrayIso.carries ..
    cross := by intros; apply Gear.loc_eq; exact ArrayIso.loc ..
  }
  change (T.array k).mult = (R.unit.array k).rank * (T.mult * 1)
  rw [ETape.array_mult,ArrayIso.unit_rank,mul_one]

private theorem fits [Arith.NeutralTensor R] (h : T.Valid) : Fits T := by
  intro k
  cases isEmpty_or_nonempty (Idx k)
  · have hk : IsZeroA k := Mat.ext fun i _ => isEmptyElim i
    exact ⟨h.pos, h.short, h.places, Or.inr {
      mult := by simp [ETape.array_mult]
      tape := fun w => (T.T w).objArrays.map_isZero hk
      tapeG := fun w => (T.T w).genArrays.map_isZero hk
      slot := fun B w => (T.S B w).objArrays.map_isZero hk
      slotG := fun B w => (T.S B w).genArrays.map_isZero hk
    }⟩
  · exact (pos_case k h).fit

theorem FitKit.proved : FitKit where
  array _ _ _ h := fits h

end OAI.NumberTheory.Langlands.GaloisReciprocity
