module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Pattern.PatternWeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tint.TintPlace

/-!
# Places in full mode
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

namespace Scene

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}

variable {L : T.Level} {S : Scene y L .all}

private theorem cancel_overlap {a b x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ⊓ y ≤ 0) :
    0 ≤ a*x ⊔ b*y := by
  rcases min_le_iff.mp h with h|h
  · rw [h.antisymm hx,mul_zero]; exact le_sup_left
  · rw [h.antisymm hy,mul_zero]; exact le_sup_right

theorem Lines.places (h : S.Lines) : S.Places := by
  unfold Places
  intro rays
  let p (t : rays) : S.R.Place := {
    path a := S.line (a • t.1)
    weight := t.1.pat.weight
    weight_pos := t.2.2
    path_mono := fun _ _ hab => (h.le_iff ..).mpr (fun _ => .of_forall fun _ =>
      mul_le_mul_of_nonneg_right hab (t.2.1 _ _))
    path_zero := by
      have e : (0 : ℝ) • t.1 = 0 := by
        ext i a
        exact zero_mul _
      rw [e,h.zero]
      rfl
    path_add a b := by
      have e : (a+b) • t.1 = a • t.1 + b • t.1 := by
        ext i z
        exact add_mul ..
      rw [e,h.add]
      rfl
    path_deg a := (h.weight _).trans ((Pattern.weight_smul _ _).trans (mul_comm ..))
  }
  refine ⟨p,fun _ _ => rfl,fun _ => rfl,fun t u hd =>
    (Tint.coprime_iff ..).mpr fun a b ha hb => ?_⟩
  constructor
  · rintro _ (rfl|rfl)
    · exact ((p t).path_mono ha).trans_eq (p t).path_zero
    · exact ((p u).path_mono hb).trans_eq (p u).path_zero
  · intro z hz
    refine le_trans ?_ ((h.lub (a • t.1) (b • u.1)).2 hz)
    rw [← h.zero, h.le_iff]
    intro i
    filter_upwards [hd i] with z hz
    exact cancel_overlap (t.2.1 _ _) (u.2.1 _ _) hz

end Scene
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
