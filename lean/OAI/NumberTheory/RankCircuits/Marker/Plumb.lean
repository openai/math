module
public import OAI.NumberTheory.RankCircuits.Marker.Magnitude
public import OAI.NumberTheory.RankCircuits.Marker.Col
public import OAI.NumberTheory.RankCircuits.Marker.Panels
public import OAI.NumberTheory.RankCircuits.Freeze.Frames
public import OAI.NumberTheory.RankCircuits.Igneous.Rate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous
open EC NSA Growth ScaleSeq
open Matrix

open MatTrop

@[scoped trop_trigger hnatCast] theorem card_marker :
    (hcard Marker : ℝˢ) = m := by
  rw [← markerCount_cast]; standardize; rw [Nat.card_fin]

@[scoped trop_trigger hnatCast] theorem card_col :
    0 ≤ (hcard Col : ℝˢ) ∧ (hcard Col : ℝˢ) < Q 501 :=
  ⟨by standardize; positivity, col_card_bound⟩

@[scoped trop_trigger hnatCast] theorem card_bit :
    0 ≤ (hcard Bit : ℝˢ) ∧ (hcard Bit : ℝˢ) < Q 501 := by
  refine ⟨by standardize; positivity, lt_of_le_of_lt ?_ col_card_bound⟩
  standardize
  exact_mod_cast Nat.card_le_card_of_injective Sum.inr (Sum.inr_injective)

section

variable (a : HGL Marker ℝ) (d : HMatrix Marker Bit ℝ) (c : HGL Bit ℝ)

@[internal] def blockGL : HGL Col ℝ := ★(panels a d c)

@[simp] theorem blockGL_one : blockGL 1 0 1 = 1 := by standardize; exact panels_one

theorem blockGL_mul (a' : HGL Marker ℝ) (d' : HMatrix Marker Bit ℝ)
    (c' : HGL Bit ℝ) :
    blockGL a d c * blockGL a' d' c' =
      blockGL (a*a') (hm a * d' + d * hm c') (c*c') := by
  standardize; exact panels_mul ..

theorem blockGL_inv :
    (blockGL a d c)⁻¹ = blockGL a⁻¹ (-(hm a⁻¹ * d * hm c⁻¹)) c⁻¹ := by
  standardize; exact panels_inv ..

theorem blockGL_inv_zero : (blockGL a 0 c)⁻¹ = blockGL a⁻¹ 0 c⁻¹ := by
  standardize; rw [panels_inv,Matrix.mul_zero,Matrix.zero_mul,neg_zero]

@[simp] theorem blockGL_mm (i : Marker) (j : Marker) :
    hm (blockGL a d c) (markCol i) (markCol j) = hm a i j := by
  standardize; rfl
@[simp] theorem blockGL_mb (i : Marker) (j : Bit) :
    hm (blockGL a d c) (markCol i) (bitCol j) = d i j := by
  standardize; rfl
@[simp] theorem blockGL_bm (i : Bit) (j : Marker) :
    hm (blockGL a d c) (bitCol i) (markCol j) = 0 := by
  standardize; rfl
@[simp] theorem blockGL_bb (i : Bit) (j : Bit) :
    hm (blockGL a d c) (bitCol i) (bitCol j) = hm c i j := by
  standardize; rfl

/-- Marker change padded with identity on bit block. -/
@[internal] def wide : HGL Col ℝ := blockGL a 0 1

@[simp] theorem wide_one : wide 1 = 1 := blockGL_one

theorem wide_mul (a' : HGL Marker ℝ) : wide (a*a') = wide a * wide a' := by
  standardize; rw [panels_mul,Matrix.mul_zero,Matrix.zero_mul,add_zero,one_mul]

@[simp] theorem wide_inv : wide a⁻¹ = (wide a)⁻¹ := by
  unfold wide; rw [blockGL_inv_zero, inv_one]

variable {G : Scale} {a d c}

theorem blockGL_mod (hc : G.Mod (hcard Col))
    (ha : G.Mod (hfrob (hm a))) (hd : G.Mod (hfrob d)) (hb : G.Mod (hfrob (hm c))) :
    G.Mod (hfrob (hm (blockGL a d c))) := by
  refine hfrob_mod hc hc fun i j => ?_
  rcases col_cases i with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
    rcases col_cases j with ⟨_,rfl⟩ | ⟨_,rfl⟩
  all_goals simp only [blockGL_mm, blockGL_mb, blockGL_bm, blockGL_bb]; trop

theorem blockGL_mild (hc : G.Mod (hcard Col))
    (ha : Mild G a) (hd : G.Mod (hfrob d)) (hb : Mild G c) :
    Mild G (blockGL a d c) := by
  refine ⟨blockGL_mod hc ha.1 hd hb.1, ?_⟩
  rw [blockGL_inv]; exact blockGL_mod hc ha.2 (by trop) hb.2

theorem wide_mild (h : Mild gS a) : Mild gS (wide a) :=
  blockGL_mild (by trop) h (by trop) (mild_one (by trop))

theorem blockGL_near (hc : G.Mod (hcard Col)) {a' : HGL Marker ℝ} {d' : HMatrix Marker Bit ℝ}
    {c' : HGL Bit ℝ} (ha : HardNear G a a') (hd : G.Tiny (hfrob (d-d')))
    (hb : HardNear G c c') : HardNear G (blockGL a d c) (blockGL a' d' c') := by
  refine hfrob_tiny hc hc fun i j => ?_
  rw [HMatrix.sub_apply]
  rcases col_cases i with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
    rcases col_cases j with ⟨_,rfl⟩ | ⟨_,rfl⟩
  all_goals
    simp only [blockGL_mm, blockGL_mb, blockGL_bm, blockGL_bb, ← HMatrix.sub_apply]
    trop

end

/-- Padding on bit coordinates. -/
@[internal] def bitPlumb : HGL Bit ℝ :=
  -- positive numbers via shadow diagonal exp
  ★[w := W, p := noiseCut](
    let l : _ → ℝ := fun b => (5*w + ((b.1.val : ℝ) - 1) - p) / 2
    { val := diagonal (fun b => Real.exp (l b))
      inv := diagonal (fun b => (Real.exp (l b))⁻¹)
      val_inv := by simp [Real.exp_ne_zero]
      inv_val := by simp [Real.exp_ne_zero] })

open Classical in
theorem bitPlumb_entry (i j : Bit) :
    hm bitPlumb i j = if i = j then slotScale (bitSlot i) else 0 := by
  standardize
  change diagonal _ i j = _
  rw [diagonal_apply]
  split <;> simp_all

open Classical in
theorem bitPlumb_inv_entry (i j : Bit) :
    hm bitPlumb⁻¹ i j = if i = j then (slotScale (bitSlot i))⁻¹ else 0 := by
  standardize
  change diagonal _ i j = _
  rw [diagonal_apply]
  split <;> simp_all

theorem bitPlumb_mod :
    (Scale.of (expU 1024)).Mod (hfrob (hm bitPlumb)) := by
  refine hfrob_mod (by trop) (by trop) fun i j => ?_
  rw [bitPlumb_entry]; split <;> trop

theorem bitPlumb_inv_tiny : gS.Tiny (hfrob (hm bitPlumb⁻¹)) := by
  refine hfrob_tiny (by trop) (by trop) fun i j => ?_
  rw [bitPlumb_inv_entry]; split <;> trop

theorem frame_mild (b : Tile) : Mild gS (frame b) := by trop [frame_bounds b]

/-- From signal or spectral coordinates to physical coordinates. -/
@[internal] def plumb (b : Tile) : HGL Col ℝ := blockGL (frame b) 0 bitPlumb

theorem plumb_mod (b : Tile) : (Scale.of (expU 1024)).Mod (hfrob (hm (plumb b))) :=
  blockGL_mod (by trop) (by trop [frame_mild b]) (by trop) bitPlumb_mod

theorem plumb_inv_mod (b : Tile) : gS.Mod (hfrob (hm ((plumb b)⁻¹))) := by
  rw [plumb,blockGL_inv_zero]
  exact blockGL_mod (by trop) (frame_mild b).2 (by trop) bitPlumb_inv_tiny.mod

theorem plumb_entry (b : Tile) (i j : Col) :
    hm (plumb b) i j = colScale j * hm (wide (frame b)) i j := by
  classical
  rcases col_cases i with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;>
    rcases col_cases j with ⟨j,rfl⟩ | ⟨j,rfl⟩
  all_goals simp [plumb,wide]
  rw [bitPlumb_entry]
  standardize
  rw [Matrix.one_apply]; by_cases h : i = j <;> simp [h]

end OAI.NumberTheory.RankCircuits.Igneous
