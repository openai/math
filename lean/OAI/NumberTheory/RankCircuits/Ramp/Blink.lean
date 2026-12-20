module

public import OAI.NumberTheory.RankCircuits.Ramp.Thermal
public import OAI.NumberTheory.RankCircuits.Marker.Realizes
public import OAI.NumberTheory.RankCircuits.Marker.Linear

/-!
Physical covariance for the beacon (marker and bit channels),
including rotation invariance.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous
open Leaf
open scoped Rack

open MatTrop

section blocks
variable {a a' : HGL Marker ℝ}
  {d d' : HMatrix Marker Bit ℝ} {c c' : HGL Bit ℝ}

private theorem block_mod
    (h : gS.Mod (hfrob (hm (blockGL a d c)))) :
    gS.Mod (hfrob (hm a)) := by
  refine hfrob_mod (by trop) (by trop) fun i j => ?_
  rw [← blockGL_mm a d c i j]
  trop

theorem block_mild (h : Mild gS (blockGL a d c)) : Mild gS a := by
  refine ⟨block_mod h.1, ?_⟩
  have k := h.2; rw [blockGL_inv] at k; exact block_mod k

theorem block_mb (h : Mild gS (blockGL a d c)) : gS.Mod (hfrob d) := by
  refine hfrob_mod (by trop) (by trop) fun i j => ?_
  rw [← blockGL_mb a d c i j]
  trop

theorem block_near (h : HardNear gS (blockGL a d c) (blockGL a' d' c')) :
    HardNear gS a a' := by
  refine hfrob_tiny (by trop) (by trop) fun i j => ?_
  rw [HMatrix.sub_apply, ← blockGL_mm a d c i j, ← blockGL_mm a' d' c' i j,
    ← HMatrix.sub_apply]
  trop
end blocks

variable (E : EC.Env)

open Matrix

theorem missing_entry (s : ℝˢ) (x : Packet E) (j : Bit) :
    |hmvec (hm bitPlumb) (missing E s x) j| ≤ primeBase E * (markSD s / expU 8) := by
  have step : hmvec (hm bitPlumb) (missing E s x) j =
      slotScale (bitSlot j) *
        ((HZMod.val (glow E s x j) : ℝˢ) - HZMod.val (Igneous.bits x j)) := by
    standardize; rw [mulVec_diagonal]; rfl
  rw [step,glow_val]
  split
  · rw [sub_self,mul_zero]
    trop
  next cold =>
    have a : 0 ≤ (HZMod.val (Igneous.bits x j) : ℝˢ) ∧
        (HZMod.val (Igneous.bits x j) : ℝˢ) < primeBase E := by
      standardize
      exact ⟨by positivity, Nat.cast_lt.mpr (ZMod.val_lt _)⟩
    rw [show HZMod.val (0 : HZMod (radix E)) = 0 by standardize; simp,hnatCast_zero]
    have q := bitBuffer s j (not_le.mp cold)
    have : slotScale (bitSlot j) ≤ markSD s / expU 8 :=
      (le_div_iff₀ (by trop)).mpr q
    cash [show 0 < expU 8 by trop, show 0 < slotScale (bitSlot j) by trop]

theorem haze_tiny (g : Move) (b : Tile)
    (h : Mild gS (physical g b)) (s : ℝˢ) (x : Packet E) :
    hvnorm (haze E g b s x) ≺ₐ[gS.v] markSD s := by
  have win : hvnorm (hmvec (hm bitPlumb) (missing E s x)) ≺ₐ[gS.v] markSD s := by
    trop [hvnorm_bound _ (by trop) (missing_entry E s x)]
  rw [physical_blocks] at h
  have eq : hmvec (hm (frame (moveTile g b))) (haze E g b s x) =
      hmvec (bleed g b) (hmvec (hm bitPlumb) (missing E s x)) := by
    unfold bleed haze
    rw [hmvec_mul, ← hmvec_mul _ (hm bitPlumb), ← hm_mul, inv_mul_cancel,hm_one,
      hmvec_mul]
    standardize; rw [one_mulVec]
  have nl := norm_lift (frame (moveTile g b)) (haze E g b s x)
  rw [eq] at nl
  trop [frame_mild (moveTile g b),block_mb h]

theorem mass_hard {F F' : Shape}
    (h : HardNear gS F' F) (mild : Mild gS F)
    {v : MVec} (m : gS.Mod (hvnorm v)) :
    massQuad F' v =ₐ[gS.v] massQuad F v := by
  refine sq_err (by trop) ?_
  rw [show hmvec (hm F') v - hmvec (hm F) v = hmvec (hm F'-hm F) v by
    standardize; exact (sub_mulVec ..).symm]
  trop

theorem moveBend_mild {g : Move} {b : Tile} (h : Mild gS (physical g b)) :
    Mild gS (hzg (moveBend g b)) := by
  rw [physical_blocks] at h
  have k := ((frame_mild (moveTile g b)).inv.mul (block_mild h)).mul (frame_mild b)
  simpa [bent, ← mul_assoc] using k

theorem blink {g : Move} {a : Shape}
    {d : HMatrix Marker Bit ℝ}
    (r : Realizes g (blockGL a d 1))
    {b : Tile}
    (near : HardNear gS (physical g b) (blockGL a d 1))
    (s : ℝˢ) (lo : -W ≤ s) (hi : s ≤ 2*W) :
    Relates gS (beacon E (a * frame b) s)
      (HChannel.pull (beacon E (frame (moveTile g b)) s)
        (opack fun x => movePacket E g b x)) := by
  have mild := block_mild r.mild
  have shape := mild.mul (frame_mild b)
  refine beacon_match E s lo hi g b _ _ (moveBend_mild (r.tiles b))
    (haze_tiny E g b (r.tiles b) s) shape (frame_mild _) ?_
  rw [physical_blocks] at near
  have n := (block_near near).mul (HardNear.refl (frame b)) (frame_mild b) mild
  rw [bent,inv_mul_cancel_right] at n
  exact fun _ m => mass_hard n shape m

theorem beacon_turn {a : Shape} (h : Turn a) (F : Shape) (s : ℝˢ) :
    beacon E (a * F) s = beacon E F s := by
  have : markCost E (a*F) s = markCost E F s := by
    funext x z
    rw [markCost,markCost,massQuad,massQuad,hm_mul,hmvec_mul,h.hvnorm]
  unfold beacon intent
  rw [this]

end OAI.NumberTheory.RankCircuits.Ramp
