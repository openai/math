module
-- OAI.NumberTheory.EllipticRank changes: Ukulele; sparse.

public import OAI.NumberTheory.RankCircuits.Bard.Reverb
public import OAI.NumberTheory.RankCircuits.Bard.Tuned
public import OAI.NumberTheory.RankCircuits.Marker.Plane
public import OAI.NumberTheory.RankCircuits.Bell.Play

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace Archive

open MW Arena ScaleSeq
variable [PlaceAPI] [SQ.Passage] (z : Archive) [z.Ukulele] [z.PitchEngine] [z.Printer] [z.Weld]

open scoped Square.CastFees
local notation "ρ" => topS.res

open Harp Sync MatTrop

variable {z} {r : Row} {t τ : ℝˢ} {x y : Vec} {F P X Y : z.Z.Pt}
local notation "g" => gS.v
local notation "ℰ" => z.harp.pitchAt r t
local notation "J" => z.harp.rateAt r t

variable {k : ℕˢ} {i j : Marker}
local notation "ê" i:max => (hsingle (markCol i) 1 : Vec)

open Igneous.Freeze (swing)

private theorem swing_plane
    (ne : i ≠ j) {c s : ℝˢ} (h : c^2 + s^2 = 1) :
    swing (wide (plane i j c s)) (ê i) = c • (ê i) - s • (ê j) ∧
    swing (wide (plane i j c s)) (ê j) = s • (ê i) + c • (ê j) := by
  simp only [swing, ← pad_single, wide_trans_pad, hm_plane ne h]
  standardize with ne
  simp [Matrix.mulVec_single, Ne.symm ne]
  constructor <;> funext z <;> cases z <;> simp [Pi.single_apply]
  all_goals split_ifs <;> ring

theorem wheel_live (d : Steady z.motionPlay k F)
    (hi : i ∈ pool k) (hj : j ∈ pool k) (ne : i ≠ j) :
    z.Wheel F (ê i) (ê j) where
  left := by trop
  right := by trop
  step h :=
    let a := plane_turn ne h
    let u := realizes_follow_turn a
    ⟨_,_,u,turn_iff.mpr (harp_padded a),d.turn u a (plane_off ne h hi hj),
     swing_plane ne h⟩

theorem reverb_live (n : z.StringOn r t F) (d : Steady z.motionPlay k F)
    (hi : i ∈ pool k) (hj : j ∈ pool k) (a : TickSpan gS τ)
    (knock : P = z.harp.knock r t (ê i) τ F) :
    ℰ (ê i) F - ℰ (ê i) P ≤ₐ[g] 3 * (ℰ (ê j) F - ℰ (ê j) P) := by
  rcases eq_or_ne i j with rfl|ne
  · trop -triggers only [pitch_knock knock (ê i)]
  exact (wheel_live d hi hj ne).reverb n a knock

end Archive
end OAI.NumberTheory.RankCircuits
