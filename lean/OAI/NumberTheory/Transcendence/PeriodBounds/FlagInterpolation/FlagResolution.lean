module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.CoordinateFormula
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Calibration
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.GraphFlags

/-!
# Size and resolution for the flag recipe

Also assembles AssignmentConstruction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

open FullBand
namespace Station

variable {Ω I : Type} [Digit] [ThermalInput] [Fintype I] [DecidableEq I]
  {B : Batch Ω} [B.VanishingBatch] {t : Therm} {S : Station B t}
  {P : PairGauge} {σ : ℕ → ℝ} {ξ : Splits} {w : I → ℤ} {d : Ω → I → ℝ}

/-- Canonically rounded gauge. -/
def knots (S : Station B t) (w : I → ℤ) (ω : Ω) (i : I) : ℝ := tick (S.train w ω i)

omit [ThermalInput] [Fintype I] [DecidableEq I] [B.VanishingBatch] in
lemma knots_close (S : Station B t) (w : I → ℤ) : ComparableFrames S.K w (S.knots w) :=
  ComparableFrames.rounded ..

namespace Ready
variable (h : S.Ready P σ)
include h

lemma gauge_const (hd : ComparableFrames S.K w d) {p} (hp : Grid.In S.N p) :
    (S.const I p).wire (fun ω => scaleD (d ω)) = (S.const I p).wire (cart (S.train w)) := by
  have e := h.fix (clear_ratio hd (S.knots_close w)) hp
  rw [jack_mul (matUnit hd.unit) (S.knots_close w).unit, ← (actByGerm (gauge B.U d)).injective.eq_iff,
    jackR hd.unit, gauge, gauge, jack_flicker (S.knots_close w).unit, jack_flicker hd.unit] at e
  exact e.symm

lemma rest (hd : ComparableFrames S.K w d) :
    S.face .plus (push (gauge B.U d)⁻¹ (std fun _ => -(S.N:ℤ))) = S.bottom I :=
  (congrArg (S.face .plus) (shows_flat (matUnit hd.unit)).eq).trans
    (h.face_std .plus (fun _ => base_mem))

variable [StateSpace.DialLaw] (q : Generic S.K S.N S.W ξ)
include q

lemma flame_flat {n : ℤ} (hn : n ∈ Set.Icc (-(S.N:ℤ)) S.N) :
    S.flame ξ (I := I) (fun _ => flatTape n) = S.const I (n,n) := by
  have i : InScale S.N (fun _ : I => n) := fun _ => hn
  rw [flame, flatTape, h.flash_one q i.fits, h.face_std .plus i, h.conj_rim .plus i,
    Side.opp, ← h.lineup_join i i]
  rfl

lemma moved_flat (hd : ComparableFrames S.K w d) {n : ℤ} (hn : n ∈ Set.Icc (-(S.N:ℤ)) S.N) :
    S.flame ξ (moved d (.one w (flatTape n))) = S.const I (n,n) :=
  (congrArg (S.flame ξ) (funext fun _ => (shows_flat (matUnit hd.unit)).eq)).trans
    (h.flame_flat q hn)

lemma state_flat (w : I → ℤ) {n : ℤ} (hn : n ∈ Set.Icc (-(S.N:ℤ)) S.N) :
    (S.assignedFlags ξ).state (.one w (flatTape n)) = (S.const I (n,n)).wire (cart (S.train w)) := by
  refine (h.round_wire (X := .one w (flatTape n)) (ξ := ξ)
    (S.knots_close w) (fun _ => fits_std.mpr (fun _ => hn))).trans ?_
  rw [h.moved_flat q (S.knots_close w) hn]
  rfl

end Ready

namespace Pitched
variable (h : S.Pitched P σ)
include h

lemma retains {M} (hd : ComparableFrames S.K w d) (hw : InScale M w)
    {H} (wide : Wide B S.N M H) :
    ((S.bottom I).wire (fun ω => scaleD (d ω))).Resolved
      ((S.top I).wire (fun ω => scaleD (d ω))) H := by
  rw [bottom, top, h.toReady.gauge_const hd base_in, h.toReady.gauge_const hd summit_in]
  exact h.train_resolved hw wide

variable [StateSpace.DialLaw] (q : Generic S.K S.N S.W ξ)
include q

lemma reach_flame {F : Fin 3 → Tape (UltraGerm B.U ℂ) I} (hf : ∀ i, Fits S.N (F i)) :
    S.reachHt (S.flame ξ F) = algebraMap ℝ _
      (t.width * (2 * (Fintype.card I * (S.N : ℝ) + ∑ i, S.slotCosts ξ i * ht (F i)))) := by
  have c i := h.face_colored .plus (hf i)
  rw [flame, h.toReady.reach_mirror (h.toReady.flash_pole hf), flash,
    (h.toReady.mosaic q).reach fun i => (c i).toInside]
  simp_rw [h.toReady.slot_colored (c _) q]
  rw [← map_sum, mul_left_comm t.width, map_mul _ 2, map_ofNat]
  congr 2
  simp [Fin.sum_univ_three, slotCosts]
  ring

lemma fireplace : S.AssignmentProperties ξ I where
  inside hf := h.toReady.flame_in hf
  state := h.toReady.round_wire
  rest := h.toReady.rest
  reach := h.reach_flame q
  retains := h.retains
  zero hd := h.toReady.moved_flat q hd (Grid.in_zero _).1
  two := h.toReady.flash_two q

end Pitched

namespace GaugeStepEstimate

variable (h : S.GaugeStepEstimate P σ)
include h

omit [DecidableEq I] in
lemma length_bottom :
    (S.bottom I).length = algebraMap ℝ _ (t.width * (-(2 * Fintype.card I * (S.N : ℝ)))) := by
  rw [bottom, Station.const, length_cfamily]
  simp_rw [h.node_length base_in]
  rw [← map_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  simp only [Grid.total]
  push_cast
  ring

variable [StateSpace.DialLaw] (q : Generic S.K S.N S.W ξ)
include q

lemma length_flame {X : Pack B.U I} (hx : X.Valid S.N)
    {d} (hd : ComparableFrames S.K X.wt d) :
    (S.flame ξ (moved d X)).length =
      algebraMap ℝ _ (t.width * ((S.assignedFlags ξ).form X + ∑ i, (X.wt i : ℝ))) := by
  have f i : Fits S.N (moved d X i) := (hx i).push (matUnit hd.unit)
  have ht i : ht (moved d X i) = ht (X.flag i) := ht_push (matUnit hd.unit) (hx i).finite
  rw [← sub_add_cancel (S.flame ξ _).length (S.bottom I).length, ← reachHt,
    h.toPitched.reach_flame q f, h.length_bottom, ← map_add]
  congr 1
  simp [ht, slotCosts, Fin.sum_univ_three, Lamp.form, assignedFlags]
  ring

omit [Fintype I] [DecidableEq I] in
lemma across : S.Across (S.assignedFlags ξ) where
  unwrap hx :=
    let p := S.knots_close _
    ⟨_, h.toReady.flame_in (fun i => (hx i).push (matUnit p.unit)),
      h.toReady.round_wire p hx, h.length_flame q hx p⟩
  center w := h.toReady.state_flat q w (Grid.in_zero _).1

end GaugeStepEstimate
end Station

theorem AssignmentConstruction.of_prerequisites [ThermalInput] [StateSpace.DialLaw] : AssignmentConstruction where
  fireplace h _ q _ _ _ := h.fireplace q

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
