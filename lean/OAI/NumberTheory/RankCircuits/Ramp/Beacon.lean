module

public import OAI.NumberTheory.RankCircuits.Ramp.Relates
public import OAI.NumberTheory.RankCircuits.Ramp.Wrap
public import OAI.NumberTheory.RankCircuits.Ramp.Mask

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous
open Leaf
open scoped Rack

/-- Marker noise std. -/
@[internal] def markSD (s : ℝˢ) : ℝˢ := hexp ((5*W+s)/2)

@[trop_trigger markSD] theorem markSD_pos (s : ℝˢ) : 0 < markSD s := Log.pos _

theorem log_markSD (s : ℝˢ) : hlog (markSD s) = (5*W+s)/2 := Log.exp _

theorem markSD_window (s : ℝˢ) (lo : -W ≤ s) (hi : s ≤ 2*W) :
    expU 1023 ≤ markSD s ∧ markSD s ≤ expU 1024 := by
  constructor
  · rw [← Log.le (by trop) (by trop), log_expU, log_markSD]
    change W ≤ _; trop
  · rw [← Log.le (by trop) (by trop), log_expU, log_markSD]
    change _ ≤ U ^ 1025; trop

theorem bitBuffer (s : ℝˢ) (b : Bit) (cold : tau (bitSlot b) < s) :
    slotScale (bitSlot b) * expU 8 ≤ markSD s := by
  rw [← Log.le (by trop) (by trop),Log.mul (by trop) (by trop),
    log_slotScale,log_expU,log_markSD,slotLog]
  change _ + U^9 ≤ _
  trop

variable (E : EC.Env)

abbrev Shape := HGL Marker ℝ
abbrev MVec := Marker ⟶ᵢ ℝˢ

@[internal] def massQuad (F : Shape) (v : MVec) : ℝˢ :=
  hvnorm (hmvec (hm F) v)^2

@[internal] def markResid (x : Packet E) (z : Marks E) : Marks E :=
  ★(z - x.1)

@[internal] def markLift (x : Packet E) (z : Marks E) : MVec :=
  unwind (markResid E x z)

@[internal] def markCost (F : Shape) (s : ℝˢ)
    (x : Packet E) (z : Marks E) : ℝˢ :=
  massQuad F ((markSD s)⁻¹ • markLift E x z)

theorem markCost_nn (F : Shape) (s : ℝˢ) (x : Packet E) (z : Marks E) :
    0 ≤ markCost E F s x z := sq_nonneg _

theorem markCost_zero (F : Shape) (s : ℝˢ) (x : Packet E) :
    markCost E F s x (marks x) = 0 := by
  have h : markLift E x (marks x) = 0 := by
    standardize
    simp [torLift,ZMod.valMinAbs_zero]
    rfl
  rw [markCost,h,smul_zero,massQuad]
  standardize; simp [Grid.vnorm]

/-- Marker-only Gibbs. -/
@[internal] def intent (F : Shape) (s : ℝˢ) : HChannel (Packet E) :=
  hot (opack fun x => opack (markCost E F s x))

/-- Bit array, with cold coordinates zeroed. -/
@[internal] def glow (s : ℝˢ) (x : Packet E) : Bits E :=
  opack fun b => if s ≤ tau (bitSlot b) then Igneous.bits x b else 0

theorem glow_val (s : ℝˢ) (x : Packet E) (b : Bit) :
    glow E s x b = if s ≤ tau (bitSlot b) then Igneous.bits x b else 0 := by
  standardize; rfl

/-- Marker core channel. -/
@[internal] def beacon (F : Shape) (s : ℝˢ) : HChannel (Packet E) :=
  HChannel.prod (intent E F s) (HChannel.delta (opack (glow E s)))

end OAI.NumberTheory.RankCircuits.Ramp
