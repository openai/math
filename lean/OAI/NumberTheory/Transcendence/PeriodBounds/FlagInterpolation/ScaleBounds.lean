module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagAssignment
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FrameChoices
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TemperedBases

/-!
# Lamp helpers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

variable {Ω I J : Type} {u : Ultrafilter Ω}
variable [Digit] {S : Scale Ω} {B : Batch Ω} {t : Therm}
variable {l h : ℝ} {N M : ℕ} {H : Ω → Region}

lemma offset_index (k : ℝ) (w : ℤ) :
    offset k w = Digit.index (-(w:ℝ) / 2 * Real.log k) :=
  offset_eq_floor ..

lemma offset_at {K : LogScale S.U} (h : S.Trace K) (w : ℤ) :
    S.AtDigit (fun ω => offset (K.height ω) w) (-(w:ℝ) / 2) := by
  simp_rw [offset_index]
  exact h.place_at _

lemma rung_at {d : Ω → ℤ} (h : S.AtDigit d l) :
    rung S d = algebraMap ℝ _ l := S.eval_tendsto_iff.mpr h

lemma floorR_box (hb : B.Box H l h) : floorR B H = algebraMap ℝ _ l := rung_at hb.lo
lemma ceilR_box (hb : B.Box H l h) : ceilR B H = algebraMap ℝ _ h := rung_at hb.hi

lemma wide_box (hb : B.Box H l h) (hl : l ≤ -horizon N M) (hh : horizon N M ≤ h) :
    Wide B N M H := by
  rw [Wide, floorR_box hb, ceilR_box hb, ← map_neg]
  exact ⟨algebraMap_mono _ hl, algebraMap_mono _ hh⟩

omit [Digit] in
lemma horizon_pos (N M) : 0 < horizon N M := by
  unfold horizon Grid.radius
  positivity

omit [Digit] in
lemma horizon_mono (N : ℕ) : Monotone (horizon N) :=
  fun _ _ e => add_le_add_left (add_le_add_right (by exact_mod_cast e) _) _

lemma Wide.smaller {M' : ℕ} (hw : Wide B N M H) (h : M' ≤ M) : Wide B N M' H :=
  have e := algebraMap_mono (Ht B.U) (horizon_mono N h)
  ⟨hw.1.trans (neg_le_neg e), e.trans hw.2⟩

section
omit [Digit]

lemma InScale.mono {w : I → ℤ} (h : InScale N w) (e : N ≤ M) : InScale M w := by
  intro i
  have := h i
  omega

variable {K : LogScale u} [Fintype I] [DecidableEq I] {w : I → ℤ}
  {F : Tape (UltraGerm u ℂ) I}
  {A : Matrix I I (UltraGerm u ℂ)}

lemma ControlledFrame.feasible (hp : ControlledFrame K w A) (ξ : Splits) (r : Fin 3) :
    Feasible K ξ r w A :=
  ⟨Thin.of_sub hp.small, Thin.of_sub hp.inv⟩

lemma Fits.poised (hf : Fits N F) (K : LogScale u) (w : I → ℤ) :
    ∃ A d, Shows F d A ∧ ControlledFrame K w A := by
  obtain ⟨d, A, hs, h, h'⟩ := hf.dressed K w
  exact ⟨A, d, hs, hs.unit, h, h'⟩

lemma ComparableFrames.poised {d : Ω → I → ℝ} (hd : ComparableFrames K w d) :
    ControlledFrame K w (gauge u d) :=
  ⟨hd.unit, hd.ratio_tilt.1, hd.ratio_tilt.2⟩

lemma ComparableFrames.poised_of {d : Ω → I → ℝ} (hd : ComparableFrames K w d)
    (hu : IsUnit A) (hm : K.log.All .sub ((gauge u d)⁻¹ * A))
    (hi : K.log.All .sub (A⁻¹ * gauge u d)) :
    ControlledFrame K w A := by
  have h := hd.feasible (ξ := Splits.single (1/2) (by norm_num) (by norm_num))
    (r := 2) hm hi
  exact ⟨hu,h.1,h.2⟩

end

namespace Lamp

variable [Arena.Facts] (L : Lamp B t) [Fintype I]

lemma form_two (w : I → ℤ) (F G : Tape (UltraGerm B.U ℂ) I) :
    L.form (.two w F G) =
      -(∑ i, (w i : ℝ)) + 2 * L.ηs * ht F + 2 * (1-L.ηs) * ht G := by
  simp [form, Pack.two]
  ring

lemma form_one (w : I → ℤ) (F : Tape (UltraGerm B.U ℂ) I) :
    L.form (.one w F) = -(∑ i, (w i : ℝ)) + 2 * ht F := by
  simp [form, Pack.one]
  ring

lemma form_two_hodge {w : I → ℤ} (F : Tape (UltraGerm B.U ℂ) I)
    {G : Tape (UltraGerm B.U ℂ) I} (h : 2 * ht G = ∑ i, w i) :
    L.form (.two w F G) =
      L.ηs * (2 * ht F - (∑ i, (w i : ℝ))) := by
  rw [form_two, ← Int.cast_sum, ← h]
  push_cast
  ring

lemma form_one_hodge {w : I → ℤ} {F : Tape (UltraGerm B.U ℂ) I}
    (h : 2 * ht F = ∑ i, w i) :
    L.form (.one w F) = 0 := by
  rw [form_one, ← Int.cast_sum, ← h]
  push_cast
  ring

/-- Effect on size of increasing the active height by one. -/
lemma form_change {X Y : Pack B.U I}
    (hw : X.wt = Y.wt) (hi : ht (X.flag 0) = ht (Y.flag 0) + 1)
    (ha : X.flag 1 = Y.flag 1) (hb : X.flag 2 = Y.flag 2) :
    L.form X = L.form Y + 2 * L.ηs := by
  rw [form, form, hw, hi, ha, hb]
  push_cast
  ring

variable {L}

lemma Ranged.length_box (hr : L.Ranged N) {X : Pack B.U I}
    (hX : X.Valid N) (hb : InScale M X.wt) (hwid : Wide B N M H)
    (hbox : B.Box H l h) :
    (L.obj H X).length -
        (Obj.anchor B (fun ω => Labels ((H ω).all (I × Bool))) t.l).length =
      algebraMap ℝ _ (t.width * (2 * Fintype.card I * h + L.form X)) := by
  rw [hr.length hX hb hwid, ceilR_box hbox, map_mul, map_add,
    map_mul, map_mul, map_ofNat, map_natCast]

end Lamp

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
