module
-- OAI.NumberTheory.EllipticRank: sparse cardinal estimates.

public import OAI.NumberTheory.RankCircuits.Igneous.Rack
public import OAI.NumberTheory.RankCircuits.Frames.Size

/-!
# Frame ensemble indexing for the marker block.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA Growth ScaleSeq

def Rack.tileCount (r : Rack) := Frames.length (Fintype.card r.Marker)
abbrev Rack.Tile (r : Rack) := Fin r.tileCount

@[internal] def tileCount : ℕˢ := ★[r := rack](r.tileCount)
abbrev Tile := HFin tileCount

theorem tileCount_pos : 0 < tileCount := by standardize; exact Frames.length_pos _

@[internal] def frameRadius : ℝˢ :=
  ★[d := markerCount]((Frames.radius d : ℝ))

private def markerBits : ℕˢ := Qbits 500 * 1000

set_option exponentiation.threshold 1024 in
private theorem marker_dyadic : markerCount = 2 ^ markerBits := by
  rw [markerCount_eq]
  unfold markerBits mN powerN
  rw [QN_pow_two]
  standardize
  simp only [pow_mul,Nat.cast_id]

private theorem bits_bound : (markerBits : ℝˢ) = Qbits 500 * 1000 := by
  unfold markerBits
  standardize
  norm_cast

private theorem std_radius {d n : ℕ} (h : d = 2 ^ n) :
    Frames.radius d ≤ 2 ^ ((3 + n*4)*n + 14 + n) := by
  rw [Frames.radius,h,Nat.clog_pow _ _ (by decide),add_assoc _ 14]
  rw [pow_add 2 ((3 + _)*_), pow_mul 2 (3 + _), pow_add 2 3,pow_mul 2 n 4]
  apply Nat.mul_le_mul le_rfl
  rw [pow_add]
  have : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
  omega

private theorem std_length {d b : ℕ} (h : Frames.radius d ≤ 2 ^ b) :
    Frames.length d ≤ 2 ^ ((b + 8*d + 2) * (d*d) * 2 + 8*d) := by
  have bin : Frames.bins d ≤ 2 ^ (b + 8*d + 2) := by
    rw [Frames.bins,pow_add,pow_add,pow_mul 2 8]
    change _ ≤ (2 ^ b * 256 ^ d) * 4
    rw [mul_assoc]
    have p : 0 < 2 ^ b * 256 ^ d := by positivity
    have := Nat.mul_le_mul_right (256 ^ d) h
    omega
  rw [Frames.length,pow_add,pow_mul 2,pow_mul 2,pow_mul 2 8]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_left bin _) _) le_rfl

private theorem frame_bits_numeric :
    (3 + markerBits * 4) * markerBits + 14 + markerBits ≤ Qbits 501 := by
  have h : (3 + (markerBits : ℝˢ) * 4) * markerBits + 14 + markerBits ≤ Qbits 501 := by
    trop [bits_bound]
  standardize with h
  norm_cast at *

private theorem frame_bits :
    ★[d := markerCount,b := Qbits 501](Frames.radius d ≤ 2 ^ b) := by
  have h := frame_bits_numeric; have h' := marker_dyadic
  standardize with h h'
  norm_cast at *
  exact (std_radius h').trans (Nat.pow_le_pow_right (by decide) h)

@[scoped trop_trigger frameRadius]
theorem frameRadius_bound : 1 ≤ frameRadius ∧ frameRadius ≤ Q 501 := by
  rw [Q_pow_two]
  have h := frame_bits; have p := markerCount_pos
  standardize with h p
  norm_cast
  exact ⟨Frames.radius_pos p, h⟩

theorem tileCount_bound : tileCount ≤ 2 ^ (markerCount ^ 4) := by
  have h : ((Qbits 501 : ℝˢ) + 8*markerCount + 2) *
      ((markerCount : ℝˢ) * markerCount) * 2 + 8*markerCount ≤ (markerCount : ℝˢ)^4 := by
    trop
  have h' := frame_bits
  standardize with h h'
  unfold Rack.tileCount Rack.Marker
  rw [Fintype.card_fin]
  norm_cast at *
  exact (std_length h').trans (Nat.pow_le_pow_right (by decide) h)

theorem tileCount_log :
    0 ≤ hlog tileCount ∧ hlog tileCount ≤ m ^ 4 := by
  rw [←markerCount_cast]
  have p := tileCount_pos; have h := tileCount_bound; have q := hlog_two.2
  standardize with p h q
  norm_cast at *
  refine ⟨Real.log_nonneg (by exact_mod_cast p), ?_⟩
  apply (Real.log_le_log (by positivity) (Nat.cast_le.mpr h)).trans
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_pow]
  exact mul_le_of_le_one_right (by positivity) q

theorem tileCount_sparse : (tileCount : ℝˢ) ≤ Cloud 700000000 := by
  unfold Cloud
  have h : hlog tileCount ≤ Slack 700000000 := by trop [tileCount_log]
  have p := tileCount_pos
  standardize with h p
  exact (Real.log_le_iff_le_exp (by positivity)).mp h

instance : Testable Tile := by
  rw [testable_iff_card, show hcard Tile = tileCount by standardize; simp]
  have : 0 ≤ (tileCount : ℝˢ) := by standardize; positivity
  trop [tileCount_sparse]

end OAI.NumberTheory.RankCircuits.Igneous
